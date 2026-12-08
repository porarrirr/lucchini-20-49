#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Bits=vector<U>;
int q=4, bits=2, wm=255, n=1024, d=7, nb;
int fm(int a,int b){int r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&q)a^=(q==2?3:7);}return r;}
int enc(int a,int b,int c,int e,int h=0){return a|(b<<bits)|(c<<(2*bits))|(e<<(3*bits))|(h<<(4*bits));}
int mul(int a,int b){int w=a&wm,h=a>>(4*bits),v=b&wm,j=b>>(4*bits);return w^v^fm(h,(v>>bits)&(q-1))^(fm(h,(v>>(3*bits))&(q-1))<<(2*bits))^((h^j)<<(4*bits));}
bool good(int x){if(x>>(4*bits))return false;int a=x&(q-1),b=(x>>bits)&(q-1),c=(x>>(2*bits))&(q-1),e=(x>>(3*bits))&(q-1);return fm(a,e)!=fm(b,c);}
int first(const Bits& v){for(int i=0;i<nb;++i)if(v[i])return 64*i+__builtin_ctzll(v[i]);return -1;}
void xorfrom(Bits& a,const Bits& b,int k){for(int i=k;i<nb;++i)a[i]^=b[i];}
struct Row{Bits lo,hi;};
vector<Bits> even;int re=0;
void push2(Bits v){for(int k;(k=first(v))>=0;){if(even[k].empty()){even[k]=move(v);++re;return;}xorfrom(v,even[k],k/64);}}
bool contains2(Bits v){for(int k;(k=first(v))>=0;){if(even[k].empty())return false;xorfrom(v,even[k],k/64);}return true;}
void add(Row& v,int j,int sign){if(j<0)return;int k=j/64;U b=U(1)<<(j%64);if(v.lo[k]&b)v.hi[k]^=b;if(sign<0)v.hi[k]^=b;v.lo[k]^=b;}
vector<Bits> dual, coeff; vector<U> rhs, constraints; U targetmask=0; int rb=0,rc=0;
void pushconstraint(U v){while(v){int k=__builtin_ctzll(v);if(!constraints[k]){constraints[k]=v;++rc;return;}v^=constraints[k];}}
bool killed(){U v=targetmask;while(v){int k=__builtin_ctzll(v);if(!constraints[k])return false;v^=constraints[k];}return true;}
void pushdual(Row v){U r=0;for(int i=0;i<int(dual.size());++i){unsigned c=0;for(int j=0;j<nb;++j)c+=__builtin_popcountll(v.lo[j]&dual[i][j])+2*__builtin_popcountll(v.hi[j]&dual[i][j]);assert(!(c&1));if(c&2)r|=U(1)<<i;}for(int k;(k=first(v.lo))>=0;){if(coeff[k].empty()){coeff[k]=move(v.lo);rhs[k]=r;++rb;return;}xorfrom(v.lo,coeff[k],k/64);r^=rhs[k];}pushconstraint(r);}
int main(int argc,char**argv){
if(argc>1&&string(argv[1])=="2"){q=2;bits=1;wm=15;n=32;}
vector<int> gens;for(int a=1;a<q;a*=2){gens.push_back(enc(0,a,0,0));gens.push_back(enc(0,0,0,a));gens.push_back(enc(0,0,0,0,a));}
int w=enc(1,0,0,1);gens.push_back(w);d=gens.size();
vector<int> idx(n*d,-2),par(n,-1),queue={0};par[0]=0;
for(size_t k=0;k<queue.size();++k){int a=queue[k];for(int i=0;i<d;++i){int b=mul(a,gens[i]);if(par[b]<0){par[b]=a;idx[a*d+i]=-1;queue.push_back(b);}}}
assert(int(queue.size())==n);int m=0;for(int &j:idx)if(j==-2)j=m++;nb=(m+63)/64;even.resize(m);
Bits target(nb);for(int a:{0,w}){int j=idx[a*d+d-1];if(j>=0)target[j/64]^=U(1)<<(j%64);}assert(first(target)>=0);
vector<int> cyclic;for(int a=1;a<n;++a){if(good(a))continue;int a2=mul(a,a),a3=mul(a2,a);if(a2&&a>a3)continue;assert(mul(a3,a)==0);cyclic.push_back(a);}
sort(cyclic.begin(),cyclic.end(),[](int a,int b){return bool(mul(a,a))<bool(mul(b,b));});
cout<<"q="<<q<<" order="<<n<<" rank="<<m<<" cyclic="<<cyclic.size()<<endl;
if(argc>1&&string(argv[1])!="2"){ifstream f(argv[1]);string line;while(getline(f,line))if(line.rfind("DUAL ",0)==0){istringstream in(line);string tag;int k,e;in>>tag>>k;Bits a(nb);while(in>>e){int j=idx[e];assert(j>=0);a[j/64]|=U(1)<<(j%64);}int c=0;for(int j=0;j<nb;++j)c^=__builtin_parityll(a[j]&target[j]);if(c)targetmask|=U(1)<<dual.size();dual.push_back(move(a));}assert(dual.size()==7);coeff.resize(m);rhs.resize(m);constraints.resize(dual.size());}
for(int pass=(dual.empty()?0:1);pass<2;++pass){
int count=0;
for(int a:cyclic){
int ord=mul(a,a)?4:2;vector<int> rep(n,-1);vector<vector<int>> orbits;
for(int x=0;x<n;++x)if(rep[x]<0){int y=x,k=orbits.size();vector<int> v;for(int j=0;j<ord;++j){assert(rep[y]<0);rep[y]=k;v.push_back(y);y=mul(a,y);}assert(y==x);orbits.push_back(move(v));}
int s=orbits.size();vector<int> parent(s,-1),pe(s,-1),Q={0};parent[0]=0;
for(size_t k=0;k<Q.size();++k){int x=Q[k];for(int i=0;i<d;++i){int y=rep[mul(orbits[x][0],gens[i])];if(parent[y]<0){parent[y]=x;pe[y]=i;Q.push_back(y);}}}assert(int(Q.size())==s);
auto edge=[&](Row& v,int x,int i,int sign){for(int z:orbits[x])add(v,idx[z*d+i],sign);};
for(int x=0;x<s;++x)for(int i=0;i<d;++i){int y=rep[mul(orbits[x][0],gens[i])];if(y!=0&&parent[y]==x&&pe[y]==i)continue;Row v{Bits(nb),Bits(nb)};edge(v,x,i,1);for(int z=x;z;z=parent[z])edge(v,parent[z],pe[z],1);for(int z=y;z;z=parent[z])edge(v,parent[z],pe[z],-1);if(pass==0)push2(move(v.lo));else if(ord==4)pushdual(move(v));}
++count;if(count%30==0||count==int(cyclic.size()))cout<<"pass="<<pass<<" processed="<<count<<" binary="<<re<<" rank="<<rb<<" constraints="<<rc<<endl;
if((pass==0&&contains2(target))||(pass==1&&killed())){cout<<"KILLED after "<<count<<" cyclic subgroups in pass "<<pass<<endl;return 0;}
}
if(pass==0){
for(int f=0;f<m;++f)if(even[f].empty()){Bits a(nb);a[f/64]|=U(1)<<(f%64);for(int k=m-1;k>=0;--k)if(!even[k].empty()){int c=0;for(int j=k/64;j<nb;++j)c^=__builtin_parityll(even[k][j]&a[j]);if(c)a[k/64]^=U(1)<<(k%64);}int c=0;for(int j=0;j<nb;++j)c^=__builtin_parityll(a[j]&target[j]);assert(dual.size()<64);if(c)targetmask|=U(1)<<dual.size();dual.push_back(move(a));}
assert(targetmask);coeff.resize(m);rhs.resize(m);constraints.resize(dual.size());cout<<"dual dimension="<<dual.size()<<" targetmask="<<targetmask<<endl;
for(int i=0;i<int(dual.size());++i){cout<<"DUAL "<<i;for(int e=0;e<n*d;++e){int k=idx[e];if(k>=0&&(dual[i][k/64]>>(k%64)&1))cout<<" "<<e;}cout<<endl;}
}
}
cout<<"SURVIVES all cyclic subgroups; constraints="<<rc<<" dual="<<dual.size()<<endl;assert(rc==0);
auto solve=[&](Bits a,int k0){for(int k=m-1;k>=0;--k)if(!coeff[k].empty()){int c=k0<0?0:((rhs[k]>>k0)&1);for(int j=k/64;j<nb;++j)c^=__builtin_parityll(coeff[k][j]&a[j]);if(c)a[k/64]^=U(1)<<(k%64);}return a;};
for(int i=0;i<int(dual.size());++i){Bits y=solve(Bits(nb),i);cout<<"LIFT "<<i;for(int j=0;j<n*d;++j){int k=idx[j];if(k>=0){int v=((dual[i][k/64]>>(k%64))&1)+2*((y[k/64]>>(k%64))&1);if(v)cout<<" "<<j<<":"<<v;}}cout<<endl;}
for(int f=0;f<m;++f)if(coeff[f].empty()){Bits a(nb);a[f/64]|=U(1)<<(f%64);a=solve(move(a),-1);cout<<"PURE "<<f;for(int j=0;j<n*d;++j){int k=idx[j];if(k>=0&&(a[k/64]>>(k%64)&1))cout<<" "<<j;}cout<<endl;}
}
