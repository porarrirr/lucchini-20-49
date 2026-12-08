#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
int m[4][4],mat[60],hm[60][60],act[60][256],hid[256];
int fmul(int a,int b){int c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&4)a^=7;}return c;}
int dot(int a,int b,int c,int d){return m[a][b]^m[c][d];}
int multmat(int a,int b){int x=a&3,y=(a>>2)&3,z=(a>>4)&3,t=a>>6;int u=b&3,v=(b>>2)&3,w=(b>>4)&3,s=b>>6;return dot(x,u,y,w)|(dot(x,v,y,s)<<2)|(dot(z,u,t,w)<<4)|(dot(z,v,t,s)<<6);}
int op(int a,int b){int h=a>>8,k=b>>8;return ((hm[h][k])<<8)|((a&255)^act[h][b&255]);}
int id;
bool good(int q){int w=q&255;return q>>8==id && dot(w&3,w>>6,(w>>2)&3,(w>>4)&3);}
void init(){for(int i=0;i<4;i++)for(int j=0;j<4;j++)m[i][j]=fmul(i,j);int n=0;for(int a=0;a<256;a++)if(dot(a&3,a>>6,(a>>2)&3,(a>>4)&3)==1)hid[a]=n,mat[n++]=a;assert(n==60);id=hid[65];for(int i=0;i<60;i++){for(int j=0;j<60;j++)hm[i][j]=hid[multmat(mat[i],mat[j])];int a=mat[i]&3,b=(mat[i]>>2)&3,c=(mat[i]>>4)&3,d=mat[i]>>6;for(int w=0;w<256;w++){int x=w&3,y=(w>>2)&3,z=(w>>4)&3,t=w>>6;act[i][w]=dot(a,x,b,y)|(dot(c,x,d,y)<<2)|(dot(a,z,b,t)<<4)|(dot(c,z,d,t)<<6);}}}
struct Row{vector<U> b; int hi;};
ofstream record;
int N,L;vector<Row> basis;int rank0=0,rank1=0; vector<int> evenproj;int d0=0;int active=0;vector<int> E2;vector<U> target;vector<int> dual; bool killed=false;
vector<vector<U>> origMap; vector<int> origS,coordS; int origN;
int top(const vector<U>& a,int p){for(int i=p;i>=0;i--)if(a[i])return 64*i+63-__builtin_clzll(a[i]);return -1;}
inline void xorb(vector<U>&a,const vector<U>&b){for(size_t i=0;i<b.size();i++)a[i]^=b[i];}
int project(vector<U>&a){int c=0;for(int p=top(a,L-1);p>=0;p=top(a,p/64)){auto &v=basis[p].b;if(v.empty())return -1;xorb(a,v);}return c;}
void add0(vector<U> a){for(int p=top(a,L-1);p>=0;p=top(a,p/64)){auto &v=basis[p].b;if(v.empty()){a.resize(p/64+1);v=move(a);rank0++;return;}xorb(a,v);}}
// Two bits per dimension, independent mod4 addition.
int add4(int a,int b){return ((a^b)^(((a&b)&0x55555555)<<1));}
int neg4(int a){return a^((a&0x55555555)<<1);}
int evenbits(int a){int r=0;for(int i=0;i<d0;i++)if((a>>(2*i+1))&1)r|=1<<i;return r;}
int lowbits(int a){int r=0;for(int i=0;i<d0;i++)if((a>>(2*i))&1)r|=1<<i;return r;}
int reduceE(int r){while(r){int p=31-__builtin_clz(r);if(!E2[p])break;r^=E2[p];}return r;}
int targ_proj;
void adde(int r){r=reduceE(r);if(r){E2[31-__builtin_clz(r)]=r;if(reduceE(targ_proj)==0)killed=true;}}
void add1(vector<U> a,int c){for(int p=top(a,L-1);p>=0;p=top(a,p/64)){auto &v=basis[p].b;if(v.b.empty()){a.resize(p/64+1);v.b=move(a);v.hi=c;rank1++;adde(lowbits(c));return;}xorb(a,v.b);c=add4(c,neg4(v.hi));}assert(lowbits(c)==0);adde(evenbits(c));}
vector<int> Q,idx,gens,par,pe,chord;vector<vector<int>> rightv;
int gsz;
vector<int> path(int i){vector<int> e;while(i){e.push_back(pe[i]);i=par[i];}return e;}
void build(vector<int> gg){gens=gg;gsz=gg.size();int e=id<<8;Q={e};idx.assign(15360,-1);idx[e]=0;par={-1};pe={-1};for(size_t i=0;i<Q.size();i++)for(int j=0;j<gsz;j++){int a=op(Q[i],gens[j]);if(idx[a]<0){idx[a]=Q.size();Q.push_back(a);par.push_back(i);pe.push_back(i*gsz+j);}}int n=Q.size();rightv.assign(n,vector<int>(gsz));for(int i=0;i<n;i++)for(int j=0;j<gsz;j++)rightv[i][j]=idx[op(Q[i],gens[j])];chord.assign(n*gsz,-2);for(int e:pe)if(e>=0)chord[e]=-1;N=0;for(int &c:chord)if(c==-2)c=N++;L=(N+63)/64;basis.resize(N);origN=N;target.assign(L,0);for(int i:{0,rightv[0][0]})if(chord[i*gsz]>=0){int c=chord[i*gsz];target[c/64]^=1ULL<<(c%64);}assert(top(target,L-1)>=0);}
void toggle(vector<U>&a,int c){if(c>=0)a[c/64]^=1ULL<<(c%64);}
// cycles in quotient graph by left C_k action; transfer cycle to graph.
void cyc(int q,int k,bool phase0){int n=Q.size();vector<int> perm(n),orb(n,-1),rep;vector<array<int,4>> oo;for(int i=0;i<n;i++)perm[i]=idx[op(q,Q[i])];for(int i=0;i<n;i++)if(orb[i]<0){array<int,4>a;int p=i;for(int j=0;j<k;j++){orb[p]=rep.size();a[j]=p;p=perm[p];}assert(p==i);rep.push_back(i);oo.push_back(a);}int nn=rep.size();vector<int> pp(nn,-1),ee(nn,-1),queue{0};pp[0]=0;for(size_t z=0;z<queue.size();z++){int i=queue[z];for(int j=0;j<gsz;j++){int v=orb[rightv[rep[i]][j]];if(pp[v]<0){pp[v]=i;ee[v]=i*gsz+j;queue.push_back(v);}}}assert((int)queue.size()==nn);
 vector<vector<U>> pv(nn,vector<U>(L));vector<int> ps(nn);vector<vector<int>> cs(nn*gsz);vector<int> es(nn*gsz);for(int i=0;i<nn;i++)for(int j=0;j<gsz;j++)for(int r=0;r<k;r++){int c=chord[oo[i][r]*gsz+j];if(c>=0){cs[i*gsz+j].push_back(c);if(!phase0)es[i*gsz+j]=add4(es[i*gsz+j],origMap.empty()?evenproj[c]:origS[c]);}}
 for(size_t z=1;z<queue.size();z++){int i=queue[z];pv[i]=pv[pp[i]];for(int c:cs[ee[i]]){if(phase0||origMap.empty())toggle(pv[i],c);else xorb(pv[i],origMap[c]);}if(!phase0)ps[i]=add4(ps[pp[i]],es[ee[i]]);}
 for(int i=0;i<nn;i++)for(int j=0;j<gsz;j++){int v=orb[rightv[rep[i]][j]],e=i*gsz+j;if(ee[v]==e)continue;vector<U>a=pv[i];xorb(a,pv[v]);for(int c:cs[e]){if(phase0||origMap.empty())toggle(a,c);else xorb(a,origMap[c]);}if(phase0){int old=rank0;add0(move(a));if(rank0!=old)record<<2<<" "<<q<<" "<<e<<"\n";}else{int c=add4(add4(ps[i],es[e]),neg4(ps[v]));int old=rank1;add1(move(a),c);if(rank1!=old||killed)record<<4<<" "<<q<<" "<<e<<"\n";if(killed)return;}}}
void init_even(vector<int>&bad2){int n=Q.size();int e=id<<8;for(int q:bad2){vector<U> a(L);for(int edge:path(idx[q])){int i=edge/gsz,j=edge%gsz;toggle(a,chord[edge]);toggle(a,chord[idx[op(q,Q[i])]*gsz+j]);}int old=rank0;add0(move(a));if(rank0!=old)record<<1<<" "<<q<<" "<<-1<<"\n";}
 cerr<<"power2 "<<rank0<<endl;
 vector<int> selected,queue{e};vector<bool>seen(15360);seen[e]=true;for(int q:bad2)if(!seen[q]){selected.push_back(q);for(size_t i=0;i<queue.size();i++)for(int b:selected){int a=op(queue[i],b);if(!seen[a])seen[a]=true,queue.push_back(a);}cyc(q,2,true);cerr<<"inv "<<selected.size()<<" subgroup "<<queue.size()<<" rank "<<rank0<<endl;}
 evenproj.resize(N);vector<int> phi(N);for(int p=0;p<N;p++){if(basis[p].b.empty()){assert(d0<15);phi[p]=1<<d0++;}else{int c=0;auto &a=basis[p].b;for(size_t j=0;j<a.size();j++){U u=a[j];while(u){int k=64*j+__builtin_ctzll(u);u&=u-1;if(k!=p)c^=phi[k];}}phi[p]=c;}}
 for(int p=0;p<N;p++){int c=0;for(int j=0;j<d0;j++)if(phi[p]>>j&1)c|=1<<(2*j);evenproj[p]=c;}
 targ_proj=0;for(int p=0;p<N;p++)if(target[p/64]>>(p%64)&1)targ_proj^=phi[p];cerr<<"even quotient dim "<<d0<<" target "<<targ_proj<<endl;E2.resize(d0);for(auto &r:basis){vector<U>().swap(r.b);r.hi=0;}if(!targ_proj)killed=true;
}
void compress(){
 int newN=0;for(auto &r:basis)if(r.b.empty())newN++;
 if(newN==N)return;int newL=(newN+63)/64;vector<vector<U>> mp(N,vector<U>(newL));vector<int> ms(N),delta(N),ns;int j=0;
 for(int i=0;i<N;i++){
  int cur=coordS[i];auto &r=basis[i];if(r.b.empty()){mp[i][j/64]|=1ULL<<(j%64);j++;ms[i]=cur;ns.push_back(cur);}
  else {cur=add4(cur,neg4(r.hi));for(size_t k=0;k<r.b.size();k++){U u=r.b[k];while(u){int p=64*k+__builtin_ctzll(u);u&=u-1;if(p!=i){xorb(mp[i],mp[p]);cur=add4(cur,delta[p]);}}}ms[i]=cur;}
  delta[i]=add4(ms[i],neg4(coordS[i]));
 }
 if(origMap.empty()){origMap=move(mp);origS=move(ms);}
 else {for(int i=0;i<origN;i++){vector<U>a(newL);int c=origS[i];auto &old=origMap[i];for(size_t k=0;k<old.size();k++){U u=old[k];while(u){int p=64*k+__builtin_ctzll(u);u&=u-1;xorb(a,mp[p]);c=add4(c,delta[p]);}}old=move(a);origS[i]=c;}}
 coordS=move(ns);N=newN;L=newL;basis.clear();basis.resize(N);cerr<<"COMPRESS residual "<<N<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){record.open(argc>1?argv[1]:"selected_lattice.txt");assert(record);init();int e=id<<8;int x=e|65,y=hid[84]<<8,z=hid[148]<<8;
 vector<int> gg{x,y,z};
 build(gg);assert(Q.size()==15360);cerr<<"Q "<<Q.size()<<" generators "<<gg.size()<<" rank "<<N<<endl;vector<int>bad2,bad4;vector<bool> done(15360);for(int q:Q)if(q!=e&&!good(q)){int q2=op(q,q);if(q2==e)bad2.push_back(q);else if(op(q2,q2)==e&&!done[q]){bad4.push_back(q);done[q]=done[op(q2,q)]=true;}}cerr<<"bad2 "<<bad2.size()<<" C4 "<<bad4.size()<<endl;init_even(bad2);coordS=evenproj;if(killed){cerr<<"KILLED C2\n";return 0;}
 mt19937 rng(2049);shuffle(bad4.begin(),bad4.end(),rng);int i=0;for(int q:bad4){cyc(q,4,false);i++;if(i<=10||i%10==0||killed){int re=0;for(int a:E2)if(a)re++;cerr<<"C4 "<<i<<" rank "<<rank1<<" even extra "<<re<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;}if(killed){cerr<<"KILLED\n";return 0;}if(i==3||i==5||i==10||i==20||i==40||i==80||i%100==0)compress();}cerr<<"SURVIVES\n";return 1;
}
