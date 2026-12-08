#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using B=vector<U>;
struct R{B l,h;R(int k=0):l(k),h(k){}};
struct E{int m,k,no=0,ne=0;vector<R> odd;vector<B> even;E(int m):m(m),k((m+63)/64),odd(m),even(m){}
void add2(B v){for(int w=0;w<k;w++)while(v[w]){int j=w*64+__builtin_ctzll(v[w]);auto&r=even[j];if(r.empty()){r=move(v);ne++;return;}for(int t=w;t<k;t++)v[t]^=r[t];}}
bool has(B v){for(int w=0;w<k;w++)while(v[w]){int j=w*64+__builtin_ctzll(v[w]);auto&r=even[j];if(r.empty())return false;for(int t=w;t<k;t++)v[t]^=r[t];}return true;}
void push(R v){for(int w=0;w<k;w++)while(v.l[w]){int j=w*64+__builtin_ctzll(v.l[w]);auto&r=odd[j];bool plus=(v.h[w]>>(j%64))&1;if(r.l.empty()){if(plus)for(int t=w;t<k;t++)v.h[t]^=v.l[t];add2(v.l);r=move(v);no++;return;}for(int t=0;t<w;t++)v.h[t]^=r.h[t];for(int t=w;t<k;t++){U a=v.l[t],b=r.l[t];v.h[t]^=r.h[t]^(a&b)^(plus?0:b);v.l[t]=a^b;}}add2(move(v.h));}
};
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int n,d,m,z,N;cin>>n>>d>>m>>z>>N;vector<vector<int>> nxt(n,vector<int>(d)),idx(n,vector<int>(d));for(auto&r:nxt)for(auto&x:r)cin>>x;for(auto&r:idx)for(auto&x:r)cin>>x;E el(m);B target(el.k);target[z/64]=U(1)<<(z%64);int count=0;for(int it=0;it<N;it++){int a,o;cin>>a>>o;vector<int> perm(n);for(int&x:perm)cin>>x;vector<int> orb(n,-1),rep;vector<vector<int>> vs;for(int v=0;v<n;v++)if(orb[v]<0){int id=rep.size(),x=v;rep.push_back(v);vs.emplace_back();for(int i=0;i<o;i++){assert(orb[x]<0);orb[x]=id;vs.back().push_back(x);x=perm[x];}assert(x==v);}int q=rep.size();vector<int> p(q,-1),e(q,-1),seq={0};p[0]=0;for(int i=0;i<q;i++){int v=seq[i];for(int j=0;j<d;j++){int w=orb[nxt[rep[v]][j]];if(p[w]<0){p[w]=v;e[w]=j;seq.push_back(w);}}}assert(seq.size()==q);
auto edge=[&](R&r,int v,int j,bool neg){for(int x:vs[v]){int c=idx[x][j];if(c<0)continue;U bit=U(1)<<(c%64);int k=c/64;if(o==2)r.h[k]^=bit;else{r.h[k]^=(r.l[k]&bit)^(neg?bit:0);r.l[k]^=bit;}}};
for(int v=0;v<q;v++)for(int j=0;j<d;j++){int w=orb[nxt[rep[v]][j]];if(w&&p[w]==v&&e[w]==j)continue;R r(el.k);edge(r,v,j,false);for(int x=v;x;x=p[x])edge(r,p[x],e[x],false);for(int x=w;x;x=p[x])edge(r,p[x],e[x],true);if(o==2)el.add2(move(r.h));else el.push(move(r));}
if(el.has(target)){cout<<"KILLED "<<a<<" "<<o<<" "<<it+1<<" odd="<<el.no<<" even="<<el.ne<<endl;return 0;}if(++count%10==0)cerr<<"progress "<<count<<" a="<<a<<" order="<<o<<" odd="<<el.no<<" even="<<el.ne<<endl;}
cout<<"SURVIVES odd="<<el.no<<" even="<<el.ne<<endl;}
