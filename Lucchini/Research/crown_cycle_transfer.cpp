// C++17, exact Z/4 cycle transfer and conjugation closure.
#include <bits/stdc++.h>
using namespace std; using U=uint64_t; using Sparse=vector<pair<int,int>>;
int F[4][4]; using Mat=array<int,4>;
Mat mm(Mat a,Mat b){return {F[a[0]][b[0]]^F[a[1]][b[2]],F[a[0]][b[1]]^F[a[1]][b[3]],F[a[2]][b[0]]^F[a[3]][b[2]],F[a[2]][b[1]]^F[a[3]][b[3]]};}
int act(Mat a,int v){int x=v&3,y=v>>2;return (F[a[0]][x]^F[a[1]][y])|((F[a[2]][x]^F[a[3]][y])<<2);}
vector<Mat> H; int hm[60][60],ha[60][256],hi[60];
int mul(int a,int b){int h=a>>8,j=b>>8;return ((a&255)^ha[h][b&255])|(hm[h][j]<<8);}
int inv(int a){int h=hi[a>>8];return ha[h][a&255]|(h<<8);}
bool good(int a){return (a>>8)==0&&F[a&3][(a>>6)&3]!=F[(a>>2)&3][(a>>4)&3];}
struct Row{vector<U> lo,hi;vector<int> nz;int type=0;Row(){} Row(int n):lo(n),hi(n){} };
struct Echelon{int n,L;vector<Row> basis;int units=0,evens=0;long long processed=0;Echelon(int n):n(n),L((n+63)/64),basis(n){}
 void prep(Row& a,int k){a.nz.clear();for(int i=k;i<L;i++)if(a.lo[i]|a.hi[i])a.nz.push_back(i);}
 void minus(Row& a,const Row& b,int c,int k){
  if(b.nz.size()*3<(size_t)(L-k)){if(c==2){for(int i:b.nz)a.hi[i]^=b.lo[i];}else for(int i:b.nz){U v=b.lo[i],w=b.hi[i];a.hi[i]^=w^(c==1?v:0)^(a.lo[i]&v);a.lo[i]^=v;}return;} // a -= c*b; all entries before word k vanish in b
  if(c==2){for(int i=k;i<L;i++)a.hi[i]^=b.lo[i];return;}
  for(int i=k;i<L;i++){U v=b.lo[i],w=b.hi[i];a.hi[i]^=w^(c==1?v:0)^(a.lo[i]&v);a.lo[i]^=v;}
 }
 bool reduce(Row& a,bool insert){bool changed=false;for(int k=0;k<L;k++){while(a.lo[k]|a.hi[k]){int bit=__builtin_ctzll(a.lo[k]|a.hi[k]);int j=64*k+bit;U z=U(1)<<bit;int c=!!(a.lo[k]&z)+2*!!(a.hi[k]&z);Row &b=basis[j];
  if(!b.type){if(!insert)return false; if(c==3)for(int i=k;i<L;i++)a.hi[i]^=a.lo[i];a.type=(c==2?2:1);if(a.type==1)units++;else evens++;prep(a,k);b=move(a);if(b.type==2){Row twice(L);twice.hi=b.lo;reduce(twice,true);}return true;}
  if(b.type==2&&(c&1)){if(!insert)return false; if(c==3)for(int i=k;i<L;i++)a.hi[i]^=a.lo[i];a.type=1;prep(a,k);swap(a,b);units++;evens--;changed=true;minus(a,b,2,k);continue;}
  if(b.type==2){minus(a,b,1,k);}else minus(a,b,c,k);
 }}return insert?changed:true;}
 Row dense(const Sparse& s){Row a(L);for(auto [j,c]:s){U z=U(1)<<(j%64);if(c&1)a.lo[j/64]^=z;if(c&2)a.hi[j/64]^=z;}return a;}
 bool push(const Sparse&s){processed++;auto a=dense(s);return reduce(a,true);} bool contains(const Sparse&s){auto a=dense(s);return reduce(a,false);} };

// Quotient by an even submodule of corank at most 64.
struct Mixed {
 struct MRow{vector<U> a; vector<int> nz; U lo=0,hi=0;};
 int m,L,r;vector<U> red;vector<bool> pivot;vector<MRow> rows; Echelon rem;int rank=0;long long processed=0;
 Mixed(Echelon& E):m(E.n),L(E.L),r(E.n-E.evens),red(m),pivot(m),rows(m),rem(r){assert(E.units==0&&r>0&&r<=64);int j0=0;for(int j=0;j<m;j++)if(!E.basis[j].type)red[j]=U(1)<<j0++;else pivot[j]=true;
 for(int j=m-1;j>=0;j--)if(pivot[j]){auto& b=E.basis[j];for(int k:b.nz){U z=b.hi[k];if(k==j/64)z&=~(U(1)<<(j%64));while(z){int t=__builtin_ctzll(z);red[j]^=red[k*64+t];z&=z-1;}}}
 }
 MRow image(const Sparse&s){MRow a;a.a.resize(L);for(auto [j,c]:s){if(pivot[j]&&(c&1))a.a[j/64]^=U(1)<<(j%64);U z=red[j];if(c&1){a.hi^=(a.lo&z)^(c==3?z:0);a.lo^=z;}else if(c==2)a.hi^=z;}return a;}
 bool reduce(MRow a,bool insert){for(int k=0;k<L;k++)while(a.a[k]){int j=k*64+__builtin_ctzll(a.a[k]);auto& b=rows[j];if(b.a.empty()){if(!insert)return false;for(int i=k;i<L;i++)if(a.a[i])a.nz.push_back(i);Row twice(rem.L);twice.hi[0]=a.lo;rem.reduce(twice,true);b=move(a);rank++;return true;}
 a.hi^=b.hi^b.lo^(a.lo&b.lo);a.lo^=b.lo;if(b.nz.size()*3<(size_t)(L-k)){for(int i:b.nz)a.a[i]^=b.a[i];}else for(int i=k;i<L;i++)a.a[i]^=b.a[i];}
 Row b(rem.L);b.lo[0]=a.lo;b.hi[0]=a.hi;return rem.reduce(b,insert);}
 bool push(const Sparse&s){processed++;return reduce(image(s),true);}bool contains(const Sparse&s){return reduce(image(s),false);}
};
int main(int argc,char**argv){string mode=argc>1?argv[1]:"full";for(int a=0;a<4;a++)for(int b=0;b<4;b++){int x=a,y=b,r=0;while(y){if(y&1)r^=x;y>>=1;x<<=1;if(x&4)x^=7;}F[a][b]=r;}
 H.push_back({1,0,0,1});for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)for(int d=0;d<4;d++)if((F[a][d]^F[b][c])==1&&Mat{a,b,c,d}!=H[0])H.push_back({a,b,c,d});assert(H.size()==60);auto mid=[](Mat a){return find(H.begin(),H.end(),a)-H.begin();};for(int i=0;i<60;i++){for(int j=0;j<60;j++){hm[i][j]=mid(mm(H[i],H[j]));if(hm[i][j]==0)hi[i]=j;}for(int v=0;v<256;v++)ha[i][v]=act(H[i],v&15)|(act(H[i],v>>4)<<4);}
 int u=mid({1,1,0,1}),v=mid({1,2,0,1}),w=65;vector<int> gs;
 if(mode=="global"){int g2=-1;for(int h=1;h<60;h++){set<int> s={0};vector<int> qq={0};for(size_t j=0;j<qq.size();j++)for(int g:{u,h})if(s.insert(hm[qq[j]][g]).second)qq.push_back(hm[qq[j]][g]);if(s.size()==60){g2=h;break;}}assert(g2>=0);gs={u<<8,g2<<8,w};}
 else if(mode=="full")gs={4,8,64,128,u<<8,v<<8,w};
 else if(mode=="two-columns")gs={4,64,u<<8,v<<8,w};
 else if(mode=="small")gs={4,64,u<<8,w};
 else if(mode=="mixed-s3")gs={1,2,4,8,16,64,u<<8,int(mid({0,1,1,0}))<<8,w};
 else return 1;
 int d=gs.size();vector<int> elems={0};vector<int> ids(60*256,-1);ids[0]=0;for(size_t k=0;k<elems.size();k++)for(int g:gs){int a=mul(elems[k],g);if(ids[a]<0){ids[a]=elems.size();elems.push_back(a);}}int n=elems.size();vector<vector<int>> right(n,vector<int>(d)),left(d,vector<int>(n));for(int a=0;a<n;a++)for(int i=0;i<d;i++){right[a][i]=ids[mul(elems[a],gs[i])];left[i][a]=ids[mul(gs[i],elems[a])];}
 vector<int> col(n*d,-1),tree(n,-1);tree[0]=-2;for(int a=0;a<n;a++)for(int i=0;i<d;i++){int b=right[a][i];if(tree[b]==-1)tree[b]=a*d+i;}for(int b=1;b<n;b++){assert(tree[b]>=0);col[tree[b]]=-2;}int m=0;for(int &j:col)if(j==-1)j=m++;assert(m==1+n*(d-1));Echelon E(m);auto project=[&](const Sparse&s){Sparse r;for(auto [j,c]:s)if(col[j]>=0)r.push_back({col[j],c});return r;};auto canonical=[](int a){return min(a,inv(a));};vector<int> reps;set<int> seen;int bad=0;for(int a:elems){if(a==0||good(a)||mul(mul(a,a),mul(a,a)))continue;bad++;a=canonical(a);if(!seen.insert(a).second)continue;reps.push_back(a);vector<int> qq={a};for(size_t k=0;k<qq.size();k++)for(int g:gs){int b=canonical(mul(mul(g,qq[k]),inv(g)));if(seen.insert(b).second)qq.push_back(b);}}
 sort(reps.begin(),reps.end(),[](int a,int b){return make_pair(mul(a,a)!=0,a)<make_pair(mul(b,b)!=0,b);});int wi=ids[w];Sparse target={{d-1,2},{wi*d+d-1,2}};cerr<<"mode="<<mode<<" n="<<n<<" d="<<d<<" cycle-rank="<<1+n*(d-1)<<" bad_nonidentity="<<bad<<" cyclic conjugacy reps="<<reps.size()<<" generators=";for(int g:gs)cerr<<g<<",";cerr<<endl;
 auto normalize=[](Sparse s){sort(s.begin(),s.end());Sparse r;for(auto [j,c]:s){if(!r.empty()&&r.back().first==j){r.back().second=(r.back().second+c)&3;if(!r.back().second)r.pop_back();}else if(c&3)r.push_back({j,c&3});}return r;};
 unique_ptr<Mixed> M;auto push=[&](const Sparse&s){return M?M->push(project(s)):E.push(project(s));};auto contains=[&](const Sparse&s){return M?M->contains(project(s)):E.contains(project(s));};auto close=[&](Sparse s){deque<Sparse> qq;if(push(s))qq.push_back(move(s));while(!qq.empty()){auto a=move(qq.front());qq.pop_front();for(int i=0;i<d;i++){Sparse b;for(auto [j,c]:a)b.push_back({left[i][j/d]*d+j%d,c});if(push(b))qq.push_back(move(b));}}};
 auto start=chrono::steady_clock::now();int count=0;long long cycles=0;
 for(int q:reps){if(mode=="global"&&!M&&mul(q,q)!=0){M=make_unique<Mixed>(E);cerr<<"COMPRESSED C2^"<<E.evens<<" x C4^"<<M->r<<" target survives="<<!contains(target)<<endl;assert(!contains(target));E.basis.clear();E.basis.shrink_to_fit();}vector<int> cp={0};for(int a=q;a;a=mul(a,q))cp.push_back(a);int o=cp.size(),mult=4/o;vector<int> coset(n,-1),rep;vector<vector<int>> members;for(int a=0;a<n;a++)if(coset[a]<0){int j=rep.size();rep.push_back(a);members.emplace_back();for(int c:cp){int b=ids[mul(c,elems[a])];coset[b]=j;members.back().push_back(b);}}int N=rep.size();assert(N*o==n);
 vector<int> parent(N,-1),pg(N,-1);parent[0]=0;vector<int> bfs={0};for(size_t k=0;k<bfs.size();k++){int a=bfs[k];for(int i=0;i<d;i++){int b=coset[right[rep[a]][i]];if(parent[b]<0){parent[b]=a;pg[b]=i;bfs.push_back(b);}}}assert((int)bfs.size()==N);
 auto append=[&](Sparse&s,int a,int i,int c){for(int x:members[a])s.push_back({x*d+i,c});};
 for(int a=0;a<N;a++)for(int i=0;i<d;i++){int b=coset[right[rep[a]][i]];if(parent[b]==a&&pg[b]==i)continue;Sparse s;append(s,a,i,mult);for(int x=a;x;x=parent[x])append(s,parent[x],pg[x],mult);for(int x=b;x;x=parent[x])append(s,parent[x],pg[x],4-mult);s=normalize(move(s));close(move(s));cycles++;if(mode=="global"&&cycles%500==0)cerr<<"progress "<<cycles<<" rows="<<E.processed+(M?M->processed:0)<<" pivots="<<(M?M->rank:E.units)<<","<<(M?M->rem.units:M?M->rem.evens:E.evens)<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
 count++;bool killed=contains(target);if(M)cerr<<"mixed rank="<<M->rank<<" residual units="<<M->rem.units<<" residual evens="<<M->rem.evens<<endl;cerr<<"rep "<<count<<"/"<<reps.size()<<" q="<<q<<" order="<<o<<" cycles="<<cycles<<" rows="<<E.processed+(M?M->processed:0)<<" pivots="<<(M?M->rank:E.units)<<","<<(M?M->rem.units:M?M->rem.evens:E.evens)<<" survives="<<!killed<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;if(killed){cout<<"KILLED (subset of exact relations)"<<endl;return 0;}}
 if(M)cout<<"SURVIVES (all relations) C2 eliminated="<<M->rank<<" remaining C2 coordinates="<<E.evens-M->rank<<" residual C4 units="<<M->rem.units<<" residual C4 evens="<<M->rem.evens<<" initial C4 coordinates="<<M->r<<endl;else cout<<"SURVIVES (all relations) unit="<<E.units<<" even="<<E.evens<<" relation-rank="<<1+n*(d-1)<<endl;
}
