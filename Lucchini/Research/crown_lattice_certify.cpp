#define main solver_main
#include "crown_lattice_solver.cpp"
#undef main
struct In{int typ,q,e;};
struct Piv{vector<U> b,history;int input=-1,hi=0;};
struct Elim{int n,l;vector<Piv> piv;vector<int> order;Elim(int n):n(n),l((n+63)/64),piv(n){}
 void insert(vector<U>a,int hi,int input,int d=0){vector<U> h(l);int p;
  while((p=top(a,(int)a.size()-1))>=0){int k=p+d;auto &v=piv[k];if(v.input<0){a.resize(p/64+1);v.b=move(a);v.hi=hi;v.input=input;v.history=move(h);order.push_back(k);return;}xorb(a,v.b);hi^=v.hi;h[k/64]^=1ULL<<(k%64);}
  while(hi){int k=31-__builtin_clz(hi);auto &v=piv[k];if(v.input<0){v.hi=hi;v.input=input;v.history=move(h);order.push_back(k);return;}hi^=v.hi;h[k/64]^=1ULL<<(k%64);}
  assert(false&&"selected row is dependent");
 }
 vector<int> solve(vector<U>a,int hi,int d=0){vector<U>h(l);int p;while((p=top(a,(int)a.size()-1))>=0){int k=p+d;auto &v=piv[k];assert(v.input>=0);xorb(a,v.b);hi^=v.hi;h[k/64]^=1ULL<<(k%64);}
 while(hi){int k=31-__builtin_clz(hi);auto &v=piv[k];assert(v.input>=0);hi^=v.hi;h[k/64]^=1ULL<<(k%64);}
 vector<int> out;for(auto it=order.rbegin();it!=order.rend();++it){int k=*it;if(h[k/64]>>(k%64)&1){auto &v=piv[k];out.push_back(v.input);xorb(h,v.history);}}return out;
 }};
// Independently sum signed edge chains modulo 4. Lo/hi hold the two bit planes.
struct Z4{vector<U>lo,hi;Z4():lo(L),hi(L){};void edge(int c,int sign){if(c<0)return;U b=1ULL<<(c%64);int k=c/64;hi[k]^=(lo[k]&b)^(sign<0?b:0);lo[k]^=b;}void add(const Z4& b){for(int i=0;i<L;i++){hi[i]^=b.hi[i]^(lo[i]&b.lo[i]);lo[i]^=b.lo[i];}}};
struct Quot{int k;vector<int>orb,rep,pp,ee;vector<array<int,4>>oo;Quot(int q,int k):k(k){int n=Q.size();orb.assign(n,-1);for(int i=0;i<n;i++)if(orb[i]<0){array<int,4>a;int p=i;for(int j=0;j<k;j++){orb[p]=rep.size();a[j]=p;p=idx[op(q,Q[p])];}assert(p==i);rep.push_back(i);oo.push_back(a);}int nn=rep.size();pp.assign(nn,-1);ee.assign(nn,-1);vector<int>queue{0};pp[0]=0;for(size_t z=0;z<queue.size();z++){int i=queue[z];for(int j=0;j<gsz;j++){int v=orb[rightv[rep[i]][j]];if(pp[v]<0){pp[v]=i;ee[v]=i*gsz+j;queue.push_back(v);}}}assert((int)queue.size()==nn);}
 void edge(Z4& a,int e,int sign){int i=e/gsz,j=e%gsz;for(int r=0;r<k;r++)a.edge(chord[oo[i][r]*gsz+j],sign);}
 Z4 cycle(int e){Z4 a;int i=e/gsz,j=e%gsz,v=orb[rightv[rep[i]][j]];assert(ee[v]!=e);edge(a,e,1);while(i){edge(a,ee[i],1);i=pp[i];}while(v){edge(a,ee[v],-1);v=pp[v];}return a;}
};
vector<In> rows;unique_ptr<Quot> cur;int curq=-1,curk=-1;
Z4 raw(int i){auto r=rows[i];if(r.typ==1){Z4 a;for(int e:path(idx[r.q])){int i=e/gsz,j=e%gsz;a.edge(chord[e],1);a.edge(chord[idx[op(r.q,Q[i])]*gsz+j],1);}return a;}if(curq!=r.q||curk!=r.typ){cur=make_unique<Quot>(r.q,r.typ);curq=r.q;curk=r.typ;}return cur->cycle(r.e);}
int main(int argc,char**argv){init();int e=id<<8;build({e|65,hid[84]<<8,hid[148]<<8});ifstream f(argc>1?argv[1]:"selected_lattice.txt");assert(f);In r;while(f>>r.typ>>r.q>>r.e)rows.push_back(r);cerr<<"rows "<<rows.size()<<endl;Elim E(N);int ne=0;for(int i=0;i<(int)rows.size()&&rows[i].typ!=4;i++,ne++){auto z=raw(i);E.insert(move(z.lo),0,i);}cerr<<"E rank "<<E.order.size()<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
 vector<int>phi(N);int d=0;for(int p=0;p<N;p++){auto &v=E.piv[p];if(v.input<0){phi[p]=1<<d++;}else{int c=0;for(int j=0;j<(int)v.b.size();j++){U u=v.b[j];while(u){int k=64*j+__builtin_ctzll(u);u&=u-1;if(k!=p)c^=phi[k];}}phi[p]=c;}}cerr<<"d "<<d<<endl;
 auto proj=[&](const vector<U>&a){int c=0;for(int j=0;j<L;j++){U u=a[j];while(u){int k=64*j+__builtin_ctzll(u);u&=u-1;c^=phi[k];}}return c;};int t=proj(target);cerr<<"t "<<t<<endl;Elim B(N+d);for(int i=ne;i<(int)rows.size();i++){Z4 z=raw(i);int c=0;for(int j=0;j<L;j++){U u=z.lo[j];while(u){int k=64*j+__builtin_ctzll(u);u&=u-1;int a=0;for(int h=0;h<d;h++)if(phi[k]>>h&1)a|=1<<(2*h);c=add4(c,a);}}
 int ch=0;for(int h=0;h<d;h++){assert(!((c>>(2*h))&1));if(c>>(2*h+1)&1)ch|=1<<h;}ch^=proj(z.hi);B.insert(move(z.lo),ch,i,d);if((i-ne+1)%5000==0)cerr<<"B "<<i-ne+1<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;}
 cerr<<"B rank "<<B.order.size()<<endl;auto useB=B.solve(vector<U>(L),t,d);sort(useB.begin(),useB.end());cerr<<"C4 used "<<useB.size()<<endl;Z4 sum;for(int i:useB)sum.add(raw(i));assert(top(sum.lo,L-1)==-1);vector<U>diff=sum.hi;xorb(diff,target);assert(proj(diff)==0);auto useE=E.solve(diff,0);sort(useE.begin(),useE.end());cerr<<"C2 used "<<useE.size()<<endl;ofstream out(argc>2?argv[2]:"membership_certificate.txt");assert(out);for(int i:useE){auto z=raw(i);xorb(sum.hi,z.lo);out<<rows[i].typ<<' '<<rows[i].q<<' '<<rows[i].e<<'\n';}for(int i:useB)out<<rows[i].typ<<' '<<rows[i].q<<' '<<rows[i].e<<'\n';assert(sum.hi==target);cerr<<"EXACT CERTIFICATE VERIFIED: 2[x^2] equals sum of transferred cycles mod4, time "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
