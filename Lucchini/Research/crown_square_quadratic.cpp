#define main binary_main
#include "crown_square_binary.cpp"
#undef main
using Bits=vector<U>;
void xorv(Bits& a,const Bits& b){for(size_t i=0;i<b.size();++i)a[i]^=b[i];}
bool bit(const Bits&a,int i){return (a[i/64]>>(i%64))&1;}
void setb(Bits&a,int i){a[i/64]^=1ULL<<(i%64);}
vector<int> support(const Bits& a){vector<int> out;for(int i=0;i<(int)a.size();++i){U w=a[i];while(w){int j=__builtin_ctzll(w);out.push_back(i*64+j);w&=w-1;}}return out;}
Bits reduceAll(const Gauss& g,Bits v){for(int i=g.n-1;i>=0;--i)if(bit(v,i)&&!g.piv[i].empty())xorv(v,g.piv[i]);return v;}
int main(int argc,char**argv){init();vector<int> parent(N,-1),pe(N,-1),todo{0};parent[0]=0;vector<bool>tree(E);for(int e=0;e<E;++e){es[e]=e/3;et[e]=mul(e/3,gen[e%3]);}for(size_t i=0;i<todo.size();++i)for(int j=0;j<3;++j){int e=todo[i]*3+j,v=et[e];if(parent[v]<0){parent[v]=todo[i];pe[v]=e;tree[e]=true;todo.push_back(v);}}assert(todo.size()==N);for(int e=0;e<E;++e)if(!tree[e]){coord[e]=rev.size();rev.push_back(e);}ifstream f(argc>1?argv[1]:"/tmp/crown_square_binary_basis.txt");int n,d;assert(f>>n>>d);assert(n==(int)rev.size());vector<int>rem(d),rid(n,-1);for(int i=0;i<d;++i){f>>rem[i];rid[rem[i]]=i;}int words=(d+63)/64;vector<Bits> label(n,Bits(words));for(int i=0;i<n;++i){if(rid[i]>=0){setb(label[i],rid[i]);continue;}int p;assert(f>>p);assert(p==i);for(int j=0;j<=p/64;++j){U w;assert(f>>hex>>w>>dec);while(w){int k=j*64+__builtin_ctzll(w);if(k!=p){assert(k<p);xorv(label[i],label[k]);}w&=w-1;}}}int extra;assert(!(f>>extra));cerr<<"binary quotient dim="<<d<<"\n";
vector<vector<int>> basis(d);for(int i=0;i<d;++i){int e=rev[rem[i]];auto a=treePath(es[e],parent,pe),b=treePath(et[e],parent,pe);a.insert(a.end(),b.begin(),b.end());a.push_back(e);basis[i]=cancel(a);}
auto project=[&](const vector<int>& edges,int g){Bits z(words);for(int e:edges){int t=coord[mul(g,e/3)*3+e%3];if(t>=0)xorv(z,label[t]);}return z;};for(int i=0;i<d;++i){Bits u(words);setb(u,i);assert(project(basis[i],0)==u);}
if(argc>2&&string(argv[2])=="--verify-module"){
vector<vector<int>> allbasis(n);for(int i=0;i<n;++i){int e=rev[i];auto a=treePath(es[e],parent,pe),b=treePath(et[e],parent,pe);a.insert(a.end(),b.begin(),b.end());a.push_back(e);allbasis[i]=cancel(a);}
int tests=0;for(int g:gen){vector<Bits> image(d);for(int i=0;i<d;++i)image[i]=project(basis[i],g);for(int i=0;i<n;++i){Bits r(words);for(int j:support(label[i]))xorv(r,image[j]);assert(r==project(allbasis[i],g));++tests;}}
int norms=0,constants=0;for(int q:conjReps(4,false)){auto p=treePath(q,parent,pe);Bits c(words);int g=0;for(int i=0;i<4;++i){xorv(c,project(p,g));g=mul(g,q);}assert(none_of(c.begin(),c.end(),[](U w){return w;}));++constants;for(int i=0;i<d;++i){Bits r(words);g=0;for(int k=0;k<4;++k){xorv(r,project(basis[i],g));g=mul(g,q);}assert(none_of(r.begin(),r.end(),[](U w){return w;}));++norms;}}
cout<<"PASS module: "<<tests<<" generator-equivariance checks, "<<constants<<" constants, "<<norms<<" norm-basis checks\n";return 0;}
int qdim=d*(d+1)/2,qwords=(qdim+63)/64;auto index=[&](int i,int j){assert(i<j);return d+i*(2*d-i-1)/2+j-i-1;};auto gamma=[&](const Bits& v){Bits z(qwords);auto a=support(v);for(int i:a)setb(z,i);for(size_t i=0;i<a.size();++i)for(size_t j=i+1;j<a.size();++j)setb(z,index(a[i],a[j]));return z;};auto polar=[&](const Bits& a,const Bits& b){Bits z(qwords);auto av=support(a),bv=support(b);for(int i:av)for(int j:bv)if(i!=j)setb(z,index(min(i,j),max(i,j)));return z;};
Bits goodv(words);for(int e:{2,gen[2]*3+2})if(coord[e]>=0)xorv(goodv,label[coord[e]]);auto target=gamma(goodv);cerr<<"target support="<<support(goodv).size()<<" quadratic dim="<<qdim<<"\n";Gauss Q(qdim);
// Optional necessary mixed-defect constraints for order-four representatives.
if(argc>2&&string(argv[2])=="--mixed"){
for(int q:conjReps(4,false)){
 vector<Bits> nb(d,Bits(words)), n2b(d,Bits(words)), unit(d,Bits(words));
 for(int i=0;i<d;++i){setb(unit[i],i);nb[i]=project(basis[i],q);xorv(nb[i],unit[i]);n2b[i]=project(basis[i],mul(q,q));xorv(n2b[i],unit[i]);Bits norm=project(basis[i],mul(q,mul(q,q)));xorv(norm,project(basis[i],mul(q,q)));xorv(norm,project(basis[i],q));xorv(norm,unit[i]);assert(none_of(norm.begin(),norm.end(),[](U w){return w;}));}
 for(int i=0;i<d;++i)for(int j=0;j<d;++j){auto r=polar(unit[j],n2b[i]);xorv(r,polar(nb[j],nb[i]));xorv(r,polar(n2b[j],unit[i]));xorv(r,polar(n2b[j],nb[i]));xorv(r,polar(n2b[j],n2b[i]));Q.add(move(r));}
 auto r=reduceAll(Q,target);bool killed=none_of(r.begin(),r.end(),[](U w){return w;});cerr<<"mixed q="<<q<<" rank="<<Q.rank<<" target="<<(killed?"KILLED":"SURVIVES")<<"\n";if(killed)return 0;
}}
int count=0;long long rows=0;for(int q=1;q<N;++q)if(mul(q,q)==0&&!good(q)){++count;auto p=treePath(q,parent,pe);Bits a=project(p,0);xorv(a,project(p,q));Gauss B(d);vector<Bits> bu;for(int i=0;i<d;++i){Bits u=project(basis[i],q);setb(u,i);if(B.add(u))bu.push_back(u);}auto ga=gamma(a);Q.add(ga);++rows;for(size_t i=0;i<bu.size();++i){auto x=a;xorv(x,bu[i]);auto r=gamma(x);xorv(r,ga);Q.add(move(r));++rows;for(size_t j=0;j<i;++j){Q.add(polar(bu[i],bu[j]));++rows;}}auto r=reduceAll(Q,target);bool killed=none_of(r.begin(),r.end(),[](U w){return w;});if(count%10==0||killed)cerr<<"bad="<<count<<" q="<<q<<" affine rank="<<bu.size()<<" quadratic rank="<<Q.rank<<" rows="<<rows<<" target="<<(killed?"KILLED":"SURVIVES")<<"\n";if(killed)return 0;}
cerr<<"ALL BAD="<<count<<" rows="<<rows<<" rank="<<Q.rank<<" target SURVIVES\n";}
