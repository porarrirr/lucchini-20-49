#define main binary_main
#include "crown_square_binary.cpp"
#undef main
using Bits=vector<U>;
void xv(Bits&a,const Bits&b){for(size_t i=0;i<b.size();++i)a[i]^=b[i];}
bool bit(const Bits&a,int i){return (a[i/64]>>(i%64))&1;}
void flip(Bits&a,int i){a[i/64]^=1ULL<<(i%64);}
vector<int> supp(const Bits&a){vector<int>s;for(int i=0;i<(int)a.size();++i)for(U w=a[i];w;w&=w-1)s.push_back(i*64+__builtin_ctzll(w));return s;}
Bits red(const Gauss&g,Bits a){for(int i=g.n-1;i>=0;--i)if(bit(a,i)&&!g.piv[i].empty())xv(a,g.piv[i]);return a;}
bool zero(const Bits&a){return none_of(a.begin(),a.end(),[](U w){return w;});}
int dim,qdim,qwords,words;vector<Bits> labvec,squares;vector<vector<int>> supports;
int pairidx(int i,int j){return dim+i*(2*dim-i-1)/2+j-i-1;}
// Add the central part of (v,0)*(w,0): diagonals v_i*w_i and off-diagonals v_j*w_i, i<j.
void collect(Bits& z,const Bits&v,const vector<int>&sw){for(int i:sw){if(bit(v,i))flip(z,i);if(i+1==dim)continue;int src=i+1,dst=pairidx(i,i+1),len=dim-i-1;while(len){int k=min(64,len),s=src/64,b=src%64;U a=v[s]>>b;if(b&&s+1<(int)v.size())a|=v[s+1]<<(64-b);if(k<64)a&=(1ULL<<k)-1;int t=dst/64,c=dst%64;z[t]^=a<<c;if(c&&k>64-c)z[t+1]^=a>>(64-c);src+=k;dst+=k;len-=k;}}}
void selftest(){mt19937_64 rng(2049);long long trials=0;for(int d:{1,2,4,63,64,65,127,128,129,173}){dim=d;words=(dim+63)/64;qdim=dim*(dim+1)/2;qwords=(qdim+63)/64;for(int k=0;k<1000;++k){Bits v(words),w(words),z(qwords),ref(qwords);for(U &x:v)x=rng();for(U &x:w)x=rng();if(d%64){v.back()&=(1ULL<<(d%64))-1;w.back()&=(1ULL<<(d%64))-1;}collect(z,v,supp(w));for(int i=0;i<d;++i){if(bit(v,i)&&bit(w,i))flip(ref,i);for(int j=i+1;j<d;++j)if(bit(v,j)&&bit(w,i))flip(ref,pairidx(i,j));}assert(z==ref);++trials;}}cout<<"PASS "<<trials<<" collector comparisons\n";}
// Word in signed free generators -> oriented Cayley path, starting at identity.
vector<int> edgeword(const vector<int>&w){vector<int> a;int x=0;for(int g:w){int k=abs(g)-1;if(g>0){a.push_back(x*3+k+1);x=mul(x,gen[k]);}else{x=mul(x,inv(gen[k]));a.push_back(-(x*3+k+1));}}assert(x==0);return a;}
int wordvalue(const vector<int>&w){int x=0;for(int g:w)x=mul(x,g>0?gen[g-1]:inv(gen[-g-1]));return x;}
vector<int> winv(vector<int>a){reverse(a.begin(),a.end());for(int &g:a)g=-g;return a;}
void append(vector<int>&a,const vector<int>&b){a.insert(a.end(),b.begin(),b.end());}
vector<int> wpow(const vector<int>&a,int k){vector<int>b;while(k--)append(b,a);return b;}
vector<int> pathword(int x,const vector<int>&par,const vector<int>&pe,const vector<int>&rep){vector<int>w;while(par[x]!=x){w.push_back(rep[pe[x]]%3+1);x=par[x];}reverse(w.begin(),w.end());return w;}
struct Aug{Gauss ab,ce;vector<Bits> cp;Bits target;long long rows=0;vector<vector<int>> keep;size_t done=0;bool exact;Aug(int n,int m,Bits t,bool e):ab(n),ce(m),cp(n),target(move(t)),exact(e){}
 bool killed(){return zero(red(ce,target));}
 bool add(const vector<int>&e){++rows;Bits a(ab.words),v(words),z(qwords);for(int f:e){int i=coord[abs(f)-1];if(i<0)continue;flip(a,i);if(f<0)xv(z,squares[i]);collect(z,v,supports[i]);xv(v,labvec[i]);}assert(zero(v));
 for(int k=ab.words-1;k>=0;--k)while(a[k]){int h=63-__builtin_clzll(a[k]),p=64*k+h;if(ab.piv[p].empty()){a.resize(k+1);ab.piv[p]=move(a);cp[p]=move(z);++ab.rank;keep.push_back(e);return true;}xv(a,ab.piv[p]);xv(z,cp[p]);}
 if(ce.add(move(z))&&exact){keep.push_back(e);return true;}return false;}
 void close(){while(done<keep.size()){auto e=keep[done++];for(int g:gen){vector<int>f;f.reserve(e.size());for(int t:e){int a=abs(t)-1;int b=mul(g,a/3)*3+a%3+1;f.push_back(t>0?b:-b);}add(f);}if(done%1000==0){cerr<<"closure "<<done<<"/"<<keep.size()<<" ab="<<ab.rank<<" ce="<<ce.rank<<" rows="<<rows<<"\n";if(killed())return;}}}
};
int main(int argc,char**argv){if(argc>1&&string(argv[1])=="--self-test"){selftest();return 0;}bool exact=!(argc>2&&string(argv[2])=="--subset");init();vector<int>par(N,-1),pe(N,-1),todo{0},allrep(E);iota(allrep.begin(),allrep.end(),0);par[0]=0;vector<bool>tree(E);for(int e=0;e<E;++e){es[e]=e/3;et[e]=mul(e/3,gen[e%3]);}for(size_t i=0;i<todo.size();++i)for(int j=0;j<3;++j){int e=todo[i]*3+j,v=et[e];if(par[v]<0){par[v]=todo[i];pe[v]=e;tree[e]=true;todo.push_back(v);}}assert(todo.size()==N);for(int e=0;e<E;++e)if(!tree[e]){coord[e]=rev.size();rev.push_back(e);}
ifstream f(argc>1?argv[1]:"/tmp/crown_square_binary_basis.txt");int n;assert(f>>n>>dim);assert(n==(int)rev.size());vector<int>rem(dim),rid(n,-1);for(int i=0;i<dim;++i){f>>rem[i];rid[rem[i]]=i;}words=(dim+63)/64;qdim=dim*(dim+1)/2;qwords=(qdim+63)/64;labvec.assign(n,Bits(words));for(int i=0;i<n;++i){if(rid[i]>=0){flip(labvec[i],rid[i]);continue;}int p;assert(f>>p);assert(p==i);for(int j=0;j<=p/64;++j){U w;assert(f>>hex>>w>>dec);while(w){int k=j*64+__builtin_ctzll(w);if(k!=p){assert(k<p);xv(labvec[i],labvec[k]);}w&=w-1;}}}int extra;assert(!(f>>extra));
squares.assign(n,Bits(qwords));supports.resize(n);for(int i=0;i<n;++i){supports[i]=supp(labvec[i]);collect(squares[i],labvec[i],supports[i]);}
Bits goodv(words),target(qwords);for(int e:{2,gen[2]*3+2})if(coord[e]>=0)xv(goodv,labvec[coord[e]]);collect(target,goodv,supp(goodv));Aug A(n,qdim,target,exact);cerr<<"dim "<<dim<<" gamma "<<qdim<<" target support "<<supp(goodv).size()<<"\n";
// Direct constant relations from all forbidden involutions.
for(int q=1;q<N;++q)if(mul(q,q)==0&&!good(q)){auto t=pathword(q,par,pe,allrep);A.add(edgeword(wpow(t,4)));}cerr<<"constants ab="<<A.ab.rank<<" ce="<<A.ce.rank<<"\n";if(A.killed()){cerr<<"KILLED constants\n";return 0;}
for(int q:conjReps(4,false)){
 vector<int>vo(N,-1),eo(E,-1),vreps,ereps;for(int v=0;v<N;++v)if(vo[v]<0){int i=vreps.size();vreps.push_back(v);int w=v;do{vo[w]=i;w=mul(q,w);}while(w!=v);}for(int e=0;e<E;++e)if(eo[e]<0){int i=ereps.size();ereps.push_back(e);int t=e;do{eo[t]=i;t=mul(q,t/3)*3+t%3;}while(t!=e);}
 int nv=vreps.size(),ne=ereps.size();vector<vector<pair<int,int>>>out(nv);vector<int>p(nv,-1),pp(nv,-1),tq{0};p[0]=0;vector<bool>tr(ne);for(int i=0;i<ne;++i){int e=ereps[i];out[vo[es[e]]].push_back({vo[et[e]],i});}for(size_t i=0;i<tq.size();++i)for(auto [v,e]:out[tq[i]])if(p[v]<0){p[v]=tq[i];pp[v]=e;tr[e]=true;tq.push_back(v);}assert(tq.size()==size_t(nv));
 auto t=pathword(q,par,pe,allrep);assert(wordvalue(t)==q);auto tfourinv=winv(wpow(t,4));array<int,4> powers{0,q,mul(q,q),mul(mul(q,q),q)};
 for(int i=0;i<ne;++i)if(!tr[i]){int e=ereps[i];auto s=pathword(vo[es[e]],p,pp,ereps);s.push_back(e%3+1);append(s,winv(pathword(vo[et[e]],p,pp,ereps)));int g=wordvalue(s),j=find(powers.begin(),powers.end(),g)-powers.begin();assert(j<4);vector<int>w;if(j%2)w=wpow(s,4);else{append(s,winv(wpow(t,j)));assert(wordvalue(s)==0);append(s,t);w=wpow(s,4);append(w,tfourinv);}A.add(edgeword(w));if(A.rows%1000==0){cerr<<"transfer "<<q<<" row "<<A.rows<<" ab="<<A.ab.rank<<" ce="<<A.ce.rank<<"\n";if(A.killed()){cerr<<"KILLED transfer\n";return 0;}}}
 A.close();cerr<<"DONE "<<q<<" ab="<<A.ab.rank<<" ce="<<A.ce.rank<<" rows="<<A.rows<<" target="<<(A.killed()?"KILLED":"SURVIVES")<<"\n";if(A.killed())return 0;
}
assert(A.ab.rank==n-dim);if(!exact){cerr<<"SUBSET SURVIVES ab="<<A.ab.rank<<" ce="<<A.ce.rank<<" rows="<<A.rows<<"\n";return 0;}
// Basis lifts of U generate the eventual class-two kernel by the Burnside basis theorem.
vector<vector<int>> basisword(dim);for(int i=0;i<dim;++i){int e=rev[rem[i]];auto w=pathword(es[e],par,pe,allrep);w.push_back(e%3+1);append(w,winv(pathword(et[e],par,pe,allrep)));assert(wordvalue(w)==0);basisword[i]=move(w);}
vector<int> bad=conjReps(2,false), bad4=conjReps(4,false);bad.insert(bad.end(),bad4.begin(),bad4.end());
for(int q:bad){auto t=pathword(q,par,pe,allrep);A.add(edgeword(wpow(t,4)));for(int i=0;i<dim;++i){auto w=basisword[i];append(w,t);A.add(edgeword(wpow(w,4)));for(int j=0;j<dim;++j){auto z=basisword[i];append(z,basisword[j]);append(z,t);A.add(edgeword(wpow(z,4)));}if(i%10==0&&A.killed()){cerr<<"KILLED pair q="<<q<<" i="<<i<<" rows="<<A.rows<<"\n";return 0;}}
A.close();cerr<<"PAIR DONE "<<q<<" ab="<<A.ab.rank<<" ce="<<A.ce.rank<<" rows="<<A.rows<<" target="<<(A.killed()?"KILLED":"SURVIVES")<<"\n";if(A.killed())return 0;}
assert(A.done==A.keep.size());cerr<<"COMPLETE SURVIVES ab="<<A.ab.rank<<" ce="<<A.ce.rank<<" rows="<<A.rows<<"\n";
}
