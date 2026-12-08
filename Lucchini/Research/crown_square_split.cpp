#define main binary_main
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int fm(int a,int b){int r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7;}return r;}
using Mat=array<int,4>;
Mat mm(Mat x,Mat y){return {fm(x[0],y[0])^fm(x[1],y[2]),fm(x[0],y[1])^fm(x[1],y[3]),fm(x[2],y[0])^fm(x[3],y[2]),fm(x[2],y[1])^fm(x[3],y[3])};}
const int N=15360,D=3,E=N*D;vector<Mat> H;map<Mat,int> hi;int hm[60][60],act[60][256],iv[60];int mul(int x,int y){return (hm[x>>8][y>>8]<<8)|((x&255)^act[x>>8][y&255]);}int inv(int x){int h=iv[x>>8];return h*256+act[h][x&255];}int ord(int g){int x=g,k=1;while(x){x=mul(x,g);++k;}return k;}
bool good(int x){return !(x>>8)&&(fm(x&3,(x>>6)&3)^fm((x>>2)&3,(x>>4)&3));}
vector<int> gen;
void init(){Mat I={1,0,0,1};H.push_back(I);for(int a=0;a<4;++a)for(int b=0;b<4;++b)for(int c=0;c<4;++c)for(int d=0;d<4;++d){Mat x={a,b,c,d};if(x!=I&&(fm(a,d)^fm(b,c))==1)H.push_back(x);}assert(H.size()==60);for(int h=0;h<60;++h)hi[H[h]]=h;for(int h=0;h<60;++h){for(int k=0;k<60;++k){hm[h][k]=hi[mm(H[h],H[k])];if(!hm[h][k])iv[h]=k;}for(int w=0;w<256;++w){auto [a,b,c,d]=H[h];int x=w&3,y=w>>2&3,z=w>>4&3,t=w>>6&3;act[h][w]=(fm(a,x)^fm(b,y))|((fm(c,x)^fm(d,y))<<2)|((fm(a,z)^fm(b,t))<<4)|((fm(c,z)^fm(d,t))<<6);}}
for(int a=1;a<60&&!gen.size();++a)if(ord(a*256)==3)for(int b=1;b<60&&!gen.size();++b)if(ord(b*256)==5){vector<int> q{0};bool seen[60]={true};for(size_t i=0;i<q.size();++i)for(int g:{a,b}){int x=hm[q[i]][g];if(!seen[x])seen[x]=1,q.push_back(x);}if(q.size()==60)gen={a*256,b*256,65};}assert(gen.size()==3);}
vector<int> es(E),et(E),coord(E,-1),rev;vector<vector<int>> paths;vector<int> treePath(int x,const vector<int>&parent,const vector<int>&pe){vector<int> p;while(parent[x]!=x){p.push_back(pe[x]);x=parent[x];}return p;}
vector<int> cancel(vector<int> a){sort(a.begin(),a.end());vector<int> b;for(int x:a){if(b.size()&&b.back()==x)b.pop_back();else b.push_back(x);}return b;}
struct Gauss{int n,words,rank=0;vector<vector<U>> piv;Gauss(int n):n(n),words((n+63)/64),piv(n){} bool add(vector<U> r){for(int k=words-1;k>=0;--k)while(r[k]){int h=63-__builtin_clzll(r[k]),p=64*k+h;if(piv[p].empty()){r.resize(k+1);piv[p]=move(r);++rank;return true;}auto &a=piv[p];for(int j=0;j<=k;++j)r[j]^=a[j];}return false;}};
vector<vector<int>> accepted;unique_ptr<Gauss> elim;bool impose(const vector<int>& e){vector<U> r(elim->words);for(int a:e)if(coord[a]>=0)r[coord[a]/64]^=1ULL<<(coord[a]%64);if(!elim->add(move(r)))return false;accepted.push_back(e);return true;}
void closeQ(){static size_t idx=0;while(idx<accepted.size()){auto e=accepted[idx++];for(int g:gen){vector<int> f;f.reserve(e.size());for(int a:e)f.push_back(mul(g,a/3)*3+a%3);impose(f);}}}
vector<int> conjReps(int order,bool wantgood){vector<bool>seen(N);vector<int> out;for(int q=1;q<N;++q)if(!seen[q]&&ord(q)==order&&good(q)==wantgood){out.push_back(q);vector<int> todo{q};seen[q]=true;for(size_t i=0;i<todo.size();++i)for(int g:gen){int y=mul(mul(g,todo[i]),inv(g));if(!seen[y])seen[y]=true,todo.push_back(y);}}return out;}
void transfer(int q){vector<int>vo(N,-1),eo(E,-1),vreps,ereps;vector<vector<int>> members;for(int v=0;v<N;++v)if(vo[v]<0){int i=vreps.size();vreps.push_back(v);int w=v;do{vo[w]=i;w=mul(q,w);}while(w!=v);}for(int e=0;e<E;++e)if(eo[e]<0){int i=ereps.size();ereps.push_back(e);members.push_back({});int f=e;do{eo[f]=i;members.back().push_back(f);f=mul(q,f/3)*3+f%3;}while(f!=e);}int nv=vreps.size(),ne=ereps.size();vector<vector<pair<int,int>>> out(nv);vector<int> parent(nv,-1),pe(nv,-1),todo{0};parent[0]=0;for(int i=0;i<ne;++i){int e=ereps[i];out[vo[es[e]]].push_back({vo[et[e]],i});}vector<bool>tree(ne);for(size_t i=0;i<todo.size();++i)for(auto [v,e]:out[todo[i]])if(parent[v]<0){parent[v]=todo[i];pe[v]=e;tree[e]=true;todo.push_back(v);}assert(todo.size()==size_t(nv));for(int i=0;i<ne;++i)if(!tree[i]){int e=ereps[i];auto a=treePath(vo[es[e]],parent,pe),b=treePath(vo[et[e]],parent,pe);a.insert(a.end(),b.begin(),b.end());a.push_back(i);vector<int> z;for(int j:cancel(a))z.insert(z.end(),members[j].begin(),members[j].end());impose(z);}closeQ();cerr<<"transfer q="<<q<<" rank="<<elim->rank<<" remaining="<<rev.size()-elim->rank<<"\n";}
int main(int argc,char**argv){init();cerr<<"generators "<<gen[0]<<" "<<gen[1]<<" "<<gen[2]<<"\n";vector<int> parent(N,-1),pe(N,-1),todo{0};parent[0]=0;vector<bool> tree(E);for(int e=0;e<E;++e){es[e]=e/3;et[e]=mul(e/3,gen[e%3]);}for(size_t i=0;i<todo.size();++i)for(int j=0;j<3;++j){int e=todo[i]*3+j,v=et[e];if(parent[v]<0){parent[v]=todo[i];pe[v]=e;tree[e]=true;todo.push_back(v);}}assert(todo.size()==N);for(int e=0;e<E;++e)if(!tree[e]){coord[e]=rev.size();rev.push_back(e);}elim=make_unique<Gauss>(rev.size());auto reps=conjReps(4,false);cerr<<"rank="<<rev.size()<<" order4 classes="<<reps.size()<<"\n";for(int q:reps)transfer(q);cerr<<"final binary dim="<<rev.size()-elim->rank<<"\n";
vector<int> remain;for(int i=0;i<(int)rev.size();++i)if(elim->piv[i].empty())remain.push_back(i);
ofstream f(argc>1?argv[1]:"/tmp/crown_square_binary_basis.txt");assert(f);f<<rev.size()<<" "<<remain.size()<<"\n";for(int x:remain)f<<x<<" ";f<<"\n";for(int i=0;i<(int)rev.size();++i)if(!elim->piv[i].empty()){f<<i;for(U x:elim->piv[i])f<<" "<<hex<<x<<dec;f<<"\n";}
return 0;
}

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

// Agent 01: split exact augmented closure into a parity frame and central closure.
// Source collector and transfer routines above are from #96 (be74fb58...).
Bits translatedParity(const vector<int>& e,int g){
 Bits v(words);
 for(int f:e){int a=abs(f)-1,i=coord[mul(g,a/3)*3+a%3];if(i>=0)xv(v,labvec[i]);}
 return v;
}
Bits linearMap(const vector<Bits>& cols,const Bits& v){
 Bits out(words);for(int i:supp(v))xv(out,cols[i]);return out;
}
struct GammaAction{
 vector<U> lut;
 int blocks;
 GammaAction(const vector<Bits>& cols):blocks((dim+7)/8){
  lut.resize(size_t(blocks)*256*words);
  for(int b=0;b<blocks;++b)for(int k=1;k<256;++k){
   int j=__builtin_ctz(unsigned(k)),p=k&(k-1),i=8*b+j;
   size_t at=(size_t(b)*256+k)*words,prev=(size_t(b)*256+p)*words;
   for(int t=0;t<words;++t)lut[at+t]=lut[prev+t]^(i<dim?cols[i][t]:0);
  }
 }
 Bits mapvec(const Bits& v)const{
  Bits out(words);
  for(int b=0;b<blocks;++b){
   U byte=(v[b/8]>>(8*(b%8)))&255;
   const U* t=&lut[(size_t(b)*256+byte)*words];
   for(int j=0;j<words;++j)out[j]^=t[j];
  }
  return out;
 }
 Bits apply(const Bits& z)const{
  // Gamma(v) corresponds to v*v^T, polar(e_i,e_j) to E_ij+E_ji.
  vector<Bits> x(dim,Bits(words)),t(dim,Bits(words));
  for(int i=0;i<dim;++i){
   if(bit(z,i))flip(x[i],i);
   for(int j=i+1;j<dim;++j)if(bit(z,pairidx(i,j))){flip(x[i],j);flip(x[j],i);}
  }
  for(int i=0;i<dim;++i){Bits v=mapvec(x[i]);for(int j:supp(v))flip(t[j],i);}
  Bits out(qwords);
  for(int i=0;i<dim;++i){
   Bits v=mapvec(t[i]);if(bit(v,i))flip(out,i);
   for(int j=i+1;j<dim;++j)if(bit(v,j))flip(out,pairidx(i,j));
  }
  return out;
 }
};
bool insertCentral(Gauss& g,Bits r,vector<Bits>& queue){
 for(int k=g.words-1;k>=0;--k)while(r[k]){
  int h=63-__builtin_clzll(r[k]),p=64*k+h;
  if(g.piv[p].empty()){
   queue.push_back(r);r.resize(k+1);g.piv[p]=move(r);++g.rank;return true;
  }
  xv(r,g.piv[p]);
 }
 return false;
}
void pureClosure(Aug& A,const vector<GammaAction>& acts){
 vector<Bits> queue;queue.reserve(qdim);
 for(const auto& p:A.ce.piv)if(!p.empty()){Bits z=p;z.resize(qwords);queue.push_back(move(z));}
 for(size_t k=0;k<queue.size();++k){
  Bits row=queue[k];for(const auto& a:acts)insertCentral(A.ce,a.apply(row),queue);
  if(k%256==0){cerr<<"pure closure "<<k<<"/"<<queue.size()<<" rank="<<A.ce.rank<<"\n";if(A.killed())return;}
 }
 assert(queue.size()==size_t(A.ce.rank));
}
void polarAdd(Bits& z,const Bits& v,const vector<int>& sv,const Bits& w,const vector<int>& sw){
 collect(z,v,sw);collect(z,w,sv);
}
void splitSelftest(){
 mt19937_64 rng(204901);
 for(int d:{1,2,3,7,8,9,31,32,33,63,64,65,173}){
  dim=d;words=(d+63)/64;qdim=d*(d+1)/2;qwords=(qdim+63)/64;
  auto rv=[&](){Bits v(words);for(U& x:v)x=rng();if(d%64)v.back()&=(1ULL<<(d%64))-1;return v;};
  for(int trial=0;trial<20;++trial){
   vector<Bits> cols(d);for(auto& v:cols)v=rv();GammaAction a(cols);
   Bits v=rv(),w=rv(),z(qwords),expected(qwords);
   collect(z,v,supp(v));collect(z,w,supp(w));
   v=linearMap(cols,v);w=linearMap(cols,w);
   collect(expected,v,supp(v));collect(expected,w,supp(w));
   assert(a.apply(z)==expected);
   Bits zz(qwords),ee(qwords);for(int i=0;i<d;++i)for(int j=i;j<d;++j)if(rng()&1){
    if(i==j){flip(zz,i);collect(ee,cols[i],supp(cols[i]));}
    else{flip(zz,pairidx(i,j));polarAdd(ee,cols[i],supp(cols[i]),cols[j],supp(cols[j]));}
   }
   assert(a.apply(zz)==ee);
  }
 }
 cout<<"PASS 520 GammaAction comparisons\n";
}
int main(int argc,char**argv){if(argc>1&&string(argv[1])=="--make-binary")return binary_main(argc-1,argv+1);if(argc>1&&string(argv[1])=="--self-test"){selftest();return 0;}if(argc>1&&string(argv[1])=="--split-self-test"){splitSelftest();return 0;}bool exact=false;init();vector<int>par(N,-1),pe(N,-1),todo{0},allrep(E);iota(allrep.begin(),allrep.end(),0);par[0]=0;vector<bool>tree(E);for(int e=0;e<E;++e){es[e]=e/3;et[e]=mul(e/3,gen[e%3]);}for(size_t i=0;i<todo.size();++i)for(int j=0;j<3;++j){int e=todo[i]*3+j,v=et[e];if(par[v]<0){par[v]=todo[i];pe[v]=e;tree[e]=true;todo.push_back(v);}}assert(todo.size()==N);for(int e=0;e<E;++e)if(!tree[e]){coord[e]=rev.size();rev.push_back(e);}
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
assert(A.ab.rank==n-dim);
assert(A.done==A.keep.size());
cerr<<"FRAME COMPLETE rank="<<A.ab.rank<<" central="<<A.ce.rank<<" rows="<<A.rows<<"\n";
// All subsequent forbidden rows have parity in the span of the frame.
vector<vector<int>> basisword(dim),basispath(dim);
for(int i=0;i<dim;++i){
 int e=rev[rem[i]];auto w=pathword(es[e],par,pe,allrep);w.push_back(e%3+1);
 append(w,winv(pathword(et[e],par,pe,allrep)));assert(wordvalue(w)==0);
 basisword[i]=w;basispath[i]=edgeword(w);
 Bits unit(words);flip(unit,i);assert(translatedParity(basispath[i],0)==unit);
}
vector<GammaAction> actions;
for(int g:gen){
 vector<Bits> cols;for(auto& w:basispath)cols.push_back(translatedParity(w,g));
 // Check descent on all original Schreier generators, not only the quotient basis.
 for(int i=0;i<n;++i){
  int e=rev[i];auto w=pathword(es[e],par,pe,allrep);w.push_back(e%3+1);
  append(w,winv(pathword(et[e],par,pe,allrep)));
  assert(translatedParity(edgeword(w),g)==linearMap(cols,labvec[i]));
 }
 actions.emplace_back(cols);
}
cerr<<"PARITY ACTION checked "<<3LL*n<<" generator images\n";
vector<int> bad=conjReps(2,false),bad4=conjReps(4,false);
assert(bad.size()==6&&bad4.size()==15);
bad.insert(bad.end(),bad4.begin(),bad4.end());
long long mixed=0,singles=0;
for(int q:bad){
 auto t=pathword(q,par,pe,allrep);
 A.add(edgeword(wpow(t,4)));
 // All single-generator norms, including offsets of the chosen lifts.
 for(int i=0;i<dim;++i){
  auto w=basisword[i];append(w,t);A.add(edgeword(wpow(w,4)));++singles;
 }
 assert(A.ab.rank==n-dim&&A.done==A.keep.size());
 // Mixed norm of r*s: collect the six central commutators between
 // the conjugate of s at time k and the conjugate of r at time l>k.
 // It suffices to include ordered pairs of generators, including i=j.
 vector<array<Bits,4>> v(dim),suffix(dim);
 vector<array<vector<int>,4>> sv(dim),ss(dim);
 int power=0;
 for(int k=0;k<4;++k){
  for(int i=0;i<dim;++i){v[i][k]=translatedParity(basispath[i],power);sv[i][k]=supp(v[i][k]);}
  power=mul(power,q);
 }
 assert(power==0);
 for(int i=0;i<dim;++i){
  suffix[i][3]=Bits(words);
  for(int k=2;k>=0;--k){suffix[i][k]=suffix[i][k+1];xv(suffix[i][k],v[i][k+1]);ss[i][k]=supp(suffix[i][k]);}
 }
 for(int i=0;i<dim;++i)for(int j=0;j<dim;++j){
  Bits z(qwords);
  for(int k=0;k<3;++k)polarAdd(z,v[j][k],sv[j][k],suffix[i][k],ss[i][k]);
  A.ce.add(move(z));++mixed;
 }
 cerr<<"MIXED DONE "<<q<<" rank="<<A.ce.rank<<" singles="<<singles<<" mixed="<<mixed<<"\n";
 if(A.killed()){cerr<<"KILLED mixed\n";return 0;}
}
assert(singles==21LL*dim&&mixed==21LL*dim*dim);
pureClosure(A,actions);
cerr<<(A.killed()?"COMPLETE KILLED":"COMPLETE SURVIVES")<<" ab="<<A.ab.rank<<" ce="<<A.ce.rank<<" rows="<<A.rows<<" mixed="<<mixed<<"\n";
}
