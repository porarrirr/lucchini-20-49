#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using B=vector<U>;
struct R{B l,h;R(int k=0):l(k),h(k){}};
struct E{int m,k,no=0,ne=0;vector<R> odd;vector<B> even;E(int m):m(m),k((m+63)/64),odd(m),even(m){}
void add2(B v){for(int w=0;w<k;w++)while(v[w]){int j=w*64+__builtin_ctzll(v[w]);auto&r=even[j];if(r.empty()){r=move(v);ne++;return;}for(int t=w;t<k;t++)v[t]^=r[t];}}
bool has(B v){for(int w=0;w<k;w++)while(v[w]){int j=w*64+__builtin_ctzll(v[w]);auto&r=even[j];if(r.empty())return false;for(int t=w;t<k;t++)v[t]^=r[t];}return true;}
void push(R v){for(int w=0;w<k;w++)while(v.l[w]){int j=w*64+__builtin_ctzll(v.l[w]);auto&r=odd[j];bool plus=(v.h[w]>>(j%64))&1;if(r.l.empty()){if(plus)for(int t=w;t<k;t++)v.h[t]^=v.l[t];add2(v.l);r=move(v);no++;return;}for(int t=0;t<w;t++)v.h[t]^=r.h[t];for(int t=w;t<k;t++){U a=v.l[t],b=r.l[t];v.h[t]^=r.h[t]^(a&b)^(plus?0:b);v.l[t]=a^b;}}add2(move(v.h));}
};
void xorB(B&a,const B&b){for(size_t i=0;i<a.size();i++)a[i]^=b[i];}
void sumR(R&a,const R&b,bool neg=false){for(size_t i=0;i<a.l.size();i++){a.h[i]^=b.h[i]^(a.l[i]&b.l[i])^(neg?b.l[i]:0);a.l[i]^=b.l[i];}}
template<class F> void bits(const B&v,F f){for(int i=0;i<(int)v.size();i++){U x=v[i];while(x){int j=__builtin_ctzll(x);f(64*i+j);x&=x-1;}}}
R image(const R&r,const vector<R>&mp,int k){R s(k);bits(r.l,[&](int i){sumR(s,mp[i]);});bits(r.h,[&](int i){xorB(s.h,mp[i].l);});return s;}
B image2(const B&r,const vector<R>&mp,int k){B s(k);bits(r,[&](int i){xorB(s,mp[i].l);});return s;}
void compress(E&el,vector<R>&maps,B&target){int old=el.m,dim=el.m-el.no;E next(dim);int k=next.k;vector<R> mp(old,R(k));int j=dim;
// parity projection, descending triangular solve
for(int i=old-1;i>=0;i--){if(el.odd[i].l.empty()){--j;mp[i].l[j/64]=U(1)<<(j%64);}else bits(el.odd[i].l,[&](int t){if(t!=i){assert(t>i);xorB(mp[i].l,mp[t].l);}});}assert(j==0);
// integral mod-4 projection; all parity maps known, including earlier pivots
for(int i=old-1;i>=0;i--){if(el.odd[i].l.empty())continue;R s(k);bits(el.odd[i].l,[&](int t){if(t!=i)sumR(s,mp[t]);});bits(el.odd[i].h,[&](int t){xorB(s.h,mp[t].l);});assert(s.l==mp[i].l);xorB(s.h,s.l);mp[i].h=move(s.h);}
for(const auto&r:el.even)if(!r.empty())next.add2(image2(r,mp,k));
assert(el.ne-el.no==next.ne);
target=image2(target,mp,k);if(maps.empty())maps=move(mp);else for(auto&r:maps)r=image(r,mp,k);el=move(next);cerr<<"compressed "<<old<<" -> "<<dim<<" even="<<el.ne<<endl;}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int n,d,m,z,N;cin>>n>>d>>m>>z>>N;vector<vector<int>> nxt(n,vector<int>(d)),idx(n,vector<int>(d));for(auto&r:nxt)for(auto&x:r)cin>>x;for(auto&r:idx)for(auto&x:r)cin>>x;E el(m);B target(el.k);target[z/64]=U(1)<<(z%64);int count=0;vector<R> maps;for(int it=0;it<N;it++){int a,o;cin>>a>>o;vector<int> perm(n);for(int&x:perm)cin>>x;vector<int> orb(n,-1),rep;vector<vector<int>> vs;for(int v=0;v<n;v++)if(orb[v]<0){int id=rep.size(),x=v;rep.push_back(v);vs.emplace_back();for(int i=0;i<o;i++){assert(orb[x]<0);orb[x]=id;vs.back().push_back(x);x=perm[x];}assert(x==v);}int q=rep.size();vector<int> p(q,-1),e(q,-1),seq={0};p[0]=0;for(int i=0;i<q;i++){int v=seq[i];for(int j=0;j<d;j++){int w=orb[nxt[rep[v]][j]];if(p[w]<0){p[w]=v;e[w]=j;seq.push_back(w);}}}assert(seq.size()==q);
auto edge=[&](R&r,int v,int j,bool neg){for(int x:vs[v]){int c=idx[x][j];if(c<0)continue;if(!maps.empty()){if(o==2)xorB(r.h,maps[c].l);else sumR(r,maps[c],neg);continue;}U bit=U(1)<<(c%64);int k=c/64;if(o==2)r.h[k]^=bit;else{r.h[k]^=(r.l[k]&bit)^(neg?bit:0);r.l[k]^=bit;}}};
for(int v=0;v<q;v++)for(int j=0;j<d;j++){int w=orb[nxt[rep[v]][j]];if(w&&p[w]==v&&e[w]==j)continue;R r(el.k);edge(r,v,j,false);for(int x=v;x;x=p[x])edge(r,p[x],e[x],false);for(int x=w;x;x=p[x])edge(r,p[x],e[x],true);if(o==2)el.add2(move(r.h));else el.push(move(r));}
if(el.no>=max(64,el.m/2)){compress(el,maps,target);}if(el.has(target)){cout<<"KILLED "<<a<<" "<<o<<" "<<it+1<<" odd="<<el.no<<" even="<<el.ne<<endl;return 0;}if(++count%10==0)cerr<<"progress "<<count<<" a="<<a<<" order="<<o<<" odd="<<el.no<<" even="<<el.ne<<endl;}
cout<<"SURVIVES odd="<<(m-el.m+el.no)<<" even="<<(m-el.m+el.ne)<<endl;}
