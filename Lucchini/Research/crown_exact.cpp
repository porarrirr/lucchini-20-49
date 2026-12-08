#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <deque>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t; using V=vector<U>;
int M[4][4];
int mul(int a,int b){return a^b^M[a>>8][(b>>2)&3]^(M[a>>8][(b>>6)&3]<<4);}
bool good(int a){return a<256 && M[a&3][(a>>6)&3]!=M[(a>>2)&3][(a>>4)&3];}
int inv(int q){return mul(mul(q,q),q);}
struct Row {V l,h; Row(int n=0):l(n),h(n){} };
struct Basis {
 int bits,n,ro=0,re=0; vector<Row> odd;vector<V> even;
 Basis(int b):bits(b),n((b+63)/64),odd(b),even(b){}
 bool add2(V a){for(int k=0;k<n;k++)while(a[k]){int p=k*64+__builtin_ctzll(a[k]);if(even[p].empty()){even[p]=move(a);re++;return true;} for(int j=k;j<n;j++)a[j]^=even[p][j];}return false;}
 bool add(Row r){for(int k=0;k<n;k++)while(r.l[k]){int p=k*64+__builtin_ctzll(r.l[k]);if(odd[p].l.empty()){add2(r.l);odd[p]=move(r);ro++;return true;}auto &a=odd[p];U mask=U(1)<<(p%64);bool same=((r.h[k]^a.h[k])&mask)==0;for(int j=0;j<n;j++){r.h[j]^=a.h[j]^(same?a.l[j]:0)^(r.l[j]&a.l[j]);r.l[j]^=a.l[j];}}return add2(move(r.h));}
 bool contains2(V a){for(int k=0;k<n;k++)while(a[k]){int p=k*64+__builtin_ctzll(a[k]);if(even[p].empty())return false;for(int j=k;j<n;j++)a[j]^=even[p][j];}return true;}
};
struct Task {int s,q,u,i;}; // i<0 -> representative fourth power; else norm of cycle(u,i)
void run(vector<int> g){
 int d=g.size();vector<int> el{0};array<int,1024> idx;idx.fill(-1);idx[0]=0;vector<vector<int>> path(1024);bool tree[1024][8]{};
 for(size_t k=0;k<el.size();k++)for(int i=0;i<d;i++){int q=el[k],v=mul(q,g[i]);if(idx[v]<0){idx[v]=el.size();el.push_back(v);path[v]=path[q];path[v].push_back(i);tree[q][i]=true;}}
 int N=el.size(),b=0;int eid[1024][8];for(int q:el)for(int i=0;i<d;i++)eid[q][i]=tree[q][i]?-1:b++;
 Basis Z(b); vector<int> bad;for(int q:el)if(!good(q))bad.push_back(q);
 vector<int> reps;bool seen[1024]{};for(int q:bad)if(!seen[q]){reps.push_back(q);for(int s:el)seen[mul(mul(s,q),inv(s))]=true;}
 auto step=[&](Row &r,int q,int i,int sign){int j=eid[q][i];if(j>=0){U bit=U(1)<<(j%64);int k=j/64; if(sign==1){if(r.l[k]&bit)r.h[k]^=bit;}else{if(!(r.l[k]&bit))r.h[k]^=bit;}r.l[k]^=bit;}return mul(q,g[i]);};
 auto walk=[&](Row&r,int q,const vector<int>&w,int sign){for(int i:w)q=step(r,q,i,sign);return q;};
 auto make=[&](Task t){Row r(Z.n);int v=t.s;if(t.i<0){for(int j=0;j<4;j++)v=walk(r,v,path[t.q],1);assert(v==t.s);}else{for(int j=0;j<4;j++){int a=walk(r,v,path[t.u],1);step(r,a,t.i,1);walk(r,v,path[mul(t.u,g[t.i])],-1);v=mul(v,t.q);}assert(v==t.s);}return r;};
 Row target(Z.n);int v=0;for(int j=0;j<4;j++)v=step(target,v,0,1);assert(v==0);for(auto a:target.l)assert(!a);assert(any_of(target.h.begin(),target.h.end(),[](U a){return a;}));
 deque<Task> pending;long long tested=0,seed=0;bool killed=false;
 auto process=[&](Task t){tested++;if(Z.add(make(t))){pending.push_back(t);if(Z.contains2(target.h))killed=true;}};
 auto drain=[&](){while(!pending.empty()&&!killed){auto t=pending.front();pending.pop_front();for(int a:g){auto z=t;z.s=mul(a,t.s);process(z);if(killed)break;}}};
 cout<<"size="<<N<<" d="<<d<<" cycle rank="<<b<<" bad="<<bad.size()<<" conjugacy reps="<<reps.size()<<endl;
 for(int q:reps){process({0,q,0,-1});seed++;drain();if(killed)break;}
 for(int q:reps){if(killed)break;for(int u:el){if(killed)break;for(int i=0;i<d;i++)if(!tree[u][i]){process({0,q,u,i});seed++;drain();if(killed)break;}}cout<<" q="<<q<<" odd="<<Z.ro<<" even="<<Z.re<<" tested="<<tested<<endl;}
 cout<<(killed?"KILLED":"SURVIVES EXACT")<<" seed="<<seed<<" tested="<<tested<<" odd="<<Z.ro<<" even="<<Z.re<<" kernel C4^"<<b-Z.re<<" x C2^"<<Z.re-Z.ro<<endl;
}
int main(int argc,char**argv){for(int a=0;a<4;a++)for(int b=0;b<4;b++){int x=a,y=b,z=0;while(y){if(y&1)z^=x;y>>=1;x<<=1;if(x&4)x^=7;}M[a][b]=z;}vector<vector<int>> cases={{65,256,512},{65,130,256,512},{65,20,256,512},{65,130,20,40,256,512}};int k=argc>1?atoi(argv[1]):0;run(cases.at(k));}
