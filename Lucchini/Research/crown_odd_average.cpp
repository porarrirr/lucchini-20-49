// Exact binary feasibility test for a Z/4 character of the crown relation module.
// Compress by left L-invariance; L=C5 is lossless for the chosen mod-2 class.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;using U=uint64_t;using Mat=array<int,4>;
int f[4][4];int fm(int a,int b){int r=0;for(;b;b>>=1){if(b&1)r^=a;a<<=1;if(a&4)a^=7;}return r;}
Mat mm(Mat g,Mat h){return{f[g[0]][h[0]]^f[g[1]][h[2]],f[g[0]][h[1]]^f[g[1]][h[3]],f[g[2]][h[0]]^f[g[3]][h[2]],f[g[2]][h[1]]^f[g[3]][h[3]]};}
Mat I={1,0,0,1};int order(Mat h){int k=1;for(Mat g=h;g!=I;g=mm(g,h))k++;return k;}
struct Elim{int m,n,rank=0;bool fail=false;vector<vector<U>> basis;vector<char> rhs;Elim(int m):m(m),n((m+63)/64),basis(m),rhs(m){}void push(vector<U> a,bool b){int pos=n-1;while(pos>=0){if(!a[pos]){pos--;continue;}int j=64*pos+63-__builtin_clzll(a[pos]);if(basis[j].empty()){a.resize(pos+1);basis[j]=move(a);rhs[j]=b;rank++;return;}auto&r=basis[j];for(int k=0;k<=pos;k++)a[k]^=r[k];b^=rhs[j];}if(b)fail=true;}};
int main(int argc,char**argv){string mode=argc>1?argv[1]:"h";for(int a=0;a<4;a++)for(int b=0;b<4;b++)f[a][b]=fm(a,b);vector<Mat> H{I};for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)for(int d=0;d<4;d++){Mat h={a,b,c,d};if(h!=I&&(f[a][d]^f[b][c])==1)H.push_back(h);}map<Mat,int>ix;for(int i=0;i<60;i++)ix[H[i]]=i;vector<vector<int>> ht(60,vector<int>(60)),act(60,vector<int>(256));for(int i=0;i<60;i++){for(int j=0;j<60;j++)ht[i][j]=ix.at(mm(H[i],H[j]));auto[a,b,c,d]=H[i];for(int w=0;w<256;w++){int x=w&3,y=(w>>2)&3,z=(w>>4)&3,t=w>>6;act[i][w]=(f[a][x]^f[b][y])|((f[c][x]^f[d][y])<<2)|((f[a][z]^f[b][t])<<4)|((f[c][z]^f[d][t])<<6);}}auto mul=[&](int g,int k){int a=g>>8,b=k>>8;return(g&255)^act[a][k&255]^(ht[a][b]<<8);};auto good=[&](int g){return g<256&&f[g&3][g>>6]!=f[(g>>2)&3][(g>>4)&3];};int h5=0,h3=ix.at({0,1,1,1});for(int i=1;i<60;i++)if(order(H[i])==5){h5=i;break;}int w=65,n=15360,d=3;vector<int>gens{h3<<8,h5<<8,w};vector<array<int,3>> right(n);vector<array<char,3>> alpha(n);for(int g=0;g<n;g++)for(int i=0;i<3;i++){right[g][i]=mul(g,gens[i]);int w1=g&15,v2=(act[g>>8][gens[i]&255]>>4)&15;alpha[g][i]=(f[w1&3][v2>>2]^f[w1>>2][v2&3])&1;}
 vector<int>L;if(mode=="h"){for(int i=0;i<60;i++)L.push_back(i<<8);}else{int h=(mode=="c3"?h3:h5)<<8;L={0};for(int x=h;x;x=mul(x,h))L.push_back(x);}assert(mode=="h"||mode=="c3"||mode=="c5");
 vector<int>lo(n,-1),lr;for(int g=0;g<n;g++)if(lo[g]<0){int r=lr.size();lr.push_back(g);for(int x:L)lo[mul(x,g)]=r;}int k=lr.size();assert(k*(int)L.size()==n);vector<array<int,3>> var(k);for(auto&a:var)a.fill(-2);vector<int>todo{0};vector<bool>seen(k);seen[0]=true;for(size_t j=0;j<todo.size();j++)for(int i=0;i<d;i++){int g=todo[j],x=lo[right[lr[g]][i]];if(!seen[x]){seen[x]=true;todo.push_back(x);var[g][i]=-1;}}assert((int)todo.size()==k);int m=0;for(auto&a:var)for(int&i:a)if(i==-2)i=m++;assert(m==2*k+1);Elim E(m);for(int g=0;g<n;g++)for(int x:L)for(int i=0;i<d;i++)assert(alpha[mul(x,g)][i]==alpha[g][i]);
 // Only order-four BAD cyclic groups impose a condition on beta. Verify
 // order-two constraints separately: the alpha-transfer is a binary coboundary.
 set<vector<int>> bad;for(int g=1;g<n;g++){if(good(g))continue;int g2=mul(g,g);if(mul(g2,g2))continue;vector<int>C{0,g};if(g2){C.push_back(g2);C.push_back(mul(g2,g));}sort(C.begin(),C.end());bad.insert(C);}int nc=bad.size();vector<vector<int>> reps;vector<int>li;for(int x:L){int y=x;while(mul(x,y))y=mul(y,x);li.push_back(y);}while(!bad.empty()){auto C=*bad.begin();bad.erase(C);reps.push_back(C);for(size_t i=0;i<L.size();i++){vector<int>D;for(int a:C)D.push_back(mul(mul(L[i],a),li[i]));sort(D.begin(),D.end());bad.erase(D);}}sort(reps.begin(),reps.end(),[](auto&a,auto&b){return a.size()!=b.size()?a.size()>b.size():a<b;});cout<<mode<<" L="<<L.size()<<" variables="<<m<<" BAD cyclic="<<nc<<" reps="<<reps.size()<<endl;ofstream cert;if(argc>2)cert.open(argv[2]);auto start=chrono::steady_clock::now();long long rows=0;int count4=0,count2=0;
 for(size_t r=0;r<reps.size();r++){auto C=reps[r];int c=C.size(),sz=n/c;vector<int>orb(n,-1);vector<vector<int>>mem;for(int g=0;g<n;g++)if(orb[g]<0){int j=mem.size();vector<int>O;for(int x:C){int y=mul(x,g);orb[y]=j;O.push_back(y);}mem.push_back(O);}assert((int)mem.size()==sz);vector<int>ord{0},par(sz,-1);vector<array<bool,3>>tree(sz);par[0]=0;vector<vector<U>> paths;if(c==4)paths.assign(sz,vector<U>(E.n));vector<int>av(sz);auto edge=[&](int g,int i,vector<U>*v){int s=0;for(int x:mem[g]){s+=alpha[x][i];if(v){int j=var[lo[x]][i];if(j>=0)(*v)[j/64]^=1ULL<<(j%64);}}return s;};
 for(size_t j=0;j<ord.size();j++)for(int i=0;i<d;i++){int g=ord[j],h=orb[right[mem[g][0]][i]];if(par[h]<0){par[h]=g;tree[g][i]=true;ord.push_back(h);if(c==4)paths[h]=paths[g];av[h]=(av[g]+edge(g,i,c==4?&paths[h]:nullptr))&3;}}assert((int)ord.size()==sz);
 for(int g:ord){for(int i=0;i<d;i++)if(!tree[g][i]){int h=orb[right[mem[g][0]][i]];if(c==2){int s=av[g]+edge(g,i,nullptr)-av[h];assert(!(s&1));}else{vector<U> v=paths[g];for(int j=0;j<E.n;j++)v[j]^=paths[h][j];int s=(av[g]+edge(g,i,&v)-av[h])&3;assert(!(s&1));int prev=E.rank;E.push(move(v),s>>1);rows++;if(cert.is_open()&&(E.rank>prev||E.fail)){for(int x:C)cert<<x<<" ";cert<<mem[g][0]<<" "<<i<<" "<<(s>>1)<<"\n";}if(E.fail)break;}}if(E.fail)break;}
 if(c==4)count4++;else count2++;if(E.fail||r%10==0||r+1==reps.size())cout<<r+1<<"/"<<reps.size()<<" ord4="<<count4<<" ord2="<<count2<<" rows="<<rows<<" rank="<<E.rank<<" inconsistent="<<E.fail<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;if(E.fail)return 0;
 }cout<<"CONSISTENT: Z4 character detecting w^4 exists"<<endl;
}
