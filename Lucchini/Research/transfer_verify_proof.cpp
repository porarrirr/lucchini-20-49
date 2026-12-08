#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>
#include <cstring>
#include <fstream>
#include <array>
static int M,N,rank_;static std::vector<std::vector<uint64_t>> piv;static std::vector<uint32_t> rhs;static std::vector<uint64_t> temp;
struct Block{std::vector<uint64_t> table;uint32_t vals[16];unsigned comb[16];int count=0;};
static std::vector<Block> blocks;
static std::vector<std::array<int,3>> records;
static std::vector<std::vector<int>> histories,res_hist;
static std::vector<int> pivot_rec,insert_order,res_rec;
static std::vector<uint32_t> res_val;

extern "C" void elim_init(int m){M=m;N=(m+63)/64;rank_=0;piv.assign(m,{});rhs.assign(m,0);temp.resize(N);blocks.clear();blocks.resize((m+3)/4);records.clear();histories.assign(m,{});pivot_rec.assign(m,-1);insert_order.clear();res_hist.clear();res_rec.clear();res_val.clear();}
extern "C" int elim_rank(){return rank_;}
static void make_block(int b){int w=b/16,shift=(b%16)*4,len=w+1;auto &B=blocks[b];B.table.assign(16*len,0);B.vals[0]=0;B.comb[0]=0;
 for(unsigned v=1;v<16;v++){unsigned j=31-__builtin_clz(v);auto &p=piv[b*4+j];unsigned other=v^((p[w]>>shift)&15);auto* to=B.table.data()+v*len;auto* from=B.table.data()+other*len;for(int k=0;k<len;k++)to[k]=p[k]^from[k];B.vals[v]=rhs[b*4+j]^B.vals[other];B.comb[v]=(1u<<j)^B.comb[other];}
}
extern "C" int elim_push(const void* bytes,uint32_t h){
 std::memcpy(temp.data(),bytes,N*8);std::vector<int> used;
 for(int w=N-1;w>=0;){auto a=temp[w];if(!a){--w;continue;}int j=w*64+63-__builtin_clzll(a);int b=j/4;auto &B=blocks[b];
  if(!B.table.empty()){unsigned v=(a>>((b%16)*4))&15;auto * __restrict__ t=temp.data();auto * __restrict__ s=B.table.data()+v*(w+1);for(int k=0;k<=w;k++)t[k]^=s[k];h^=B.vals[v];for(unsigned z=B.comb[v];z;z&=z-1)used.push_back(b*4+__builtin_ctz(z));continue;}
  auto &p=piv[j];if(p.empty()){p.assign(temp.begin(),temp.begin()+w+1);rhs[j]=h;++rank_;histories[j]=std::move(used);pivot_rec[j]=records.size()-1;insert_order.push_back(j);if(++B.count==4)make_block(b);return -1;}
  auto * __restrict__ t=temp.data();auto * __restrict__ s=p.data();for(int k=0;k<=w;k++)t[k]^=s[k];h^=rhs[j];used.push_back(j);
 }
 if(h){res_hist.push_back(std::move(used));res_rec.push_back(records.size()-1);res_val.push_back(h);}
 return h;
}
extern "C" void elim_solve(uint32_t alpha,void* out){std::vector<uint64_t> v(N,0);for(int j=0;j<M;j++)if(!piv[j].empty()){
 unsigned parity=__builtin_parity(alpha&rhs[j]);uint64_t z=0;auto &p=piv[j];for(size_t k=0;k<p.size();k++)z^=p[k]&v[k];parity^=__builtin_parityll(z);if(parity)v[j/64]|=uint64_t(1)<<(j%64);
 }std::memcpy(out,v.data(),N*8);}
extern "C" int batch(int n,int d,int k,const int32_t* adj,const int32_t* left,const int8_t* weights,const int32_t* edgeids,const uint64_t* dual,int ndual,int cap,uint8_t* residuals){
 std::vector<int> orbit(n),reps(n),queue(n),pot(n),a(n),b(n),c(n),parent(n),pg(n);
 std::vector<uint64_t> low(N),high(N);int failures=0;
 for(int j=0;j<k;j++){
  auto p=left+(size_t)j*n;int r=0;std::fill(orbit.begin(),orbit.end(),-1);
  for(int i=0;i<n;i++)if(orbit[i]<0){reps[r]=i;int x=p[i],y=p[x],z=p[y];a[r]=x;b[r]=y;c[r]=z;orbit[i]=orbit[x]=orbit[y]=orbit[z]=r;r++;}
  std::fill(pot.begin(),pot.begin()+r,-1);pot[0]=0;parent[0]=-1;queue[0]=0;int end=1,found=0;
  for(int t=0;t<end && found<cap;t++){int u=queue[t],v=reps[u];for(int g=0;g<d && found<cap;g++){
   int w=orbit[adj[v*d+g]],value=(pot[u]+weights[v*d+g]+weights[a[u]*d+g]+weights[b[u]*d+g]+weights[c[u]*d+g])&3;
   if(pot[w]<0){pot[w]=value;parent[w]=u;pg[w]=g;queue[end++]=w;continue;}
   if(pot[w]==value)continue;
   found++;std::fill(low.begin(),low.end(),0);std::fill(high.begin(),high.end(),0);
   auto add_edge=[&](int v,int g,bool neg){int e=edgeids[v*d+g];if(e<0)return;int z=e/64;uint64_t bit=uint64_t(1)<<(e%64);high[z]^=(low[z]&bit)^(neg?bit:0);low[z]^=bit;};
   auto add_orbit=[&](int v,int g,bool neg){add_edge(reps[v],g,neg);add_edge(a[v],g,neg);add_edge(b[v],g,neg);add_edge(c[v],g,neg);};
   add_orbit(u,g,false);for(int z=u;z;z=parent[z])add_orbit(parent[z],pg[z],false);for(int z=w;z;z=parent[z])add_orbit(parent[z],pg[z],true);
   uint32_t h=0;
   for(int f=0;f<ndual;f++){unsigned sum=0,hsum=0;auto L=dual+(size_t)f*N;for(int z=0;z<N;z++){sum+=__builtin_popcountll(low[z]&L[z]);hsum+=__builtin_popcountll(high[z]&L[z]);}if(sum&1)return -2;h|=((sum/2+hsum)&1u)<<f;}
   records.push_back({j,reps[u],g});int res=elim_push(low.data(),h);if(res>=0)residuals[res]=1;
  }}
  if(found)failures++;else if(end!=r)return -3;
 }
 return failures;
}
extern "C" int extract(uint32_t target,const char* path){
 std::array<uint32_t,32> val{};std::array<std::vector<int>,32> used;
 for(int i=0;i<(int)res_val.size();i++){auto a=res_val[i];std::vector<int> v={i};while(a){int j=31-__builtin_clz(a);if(!val[j]){val[j]=a;used[j]=std::move(v);break;}a^=val[j];v.insert(v.end(),used[j].begin(),used[j].end());}}
 std::vector<uint8_t> selres(res_val.size()),selp(M),selr(records.size());
 while(target){int j=31-__builtin_clz(target);if(!val[j])return -1;target^=val[j];for(int i:used[j])selres[i]^=1;}
 for(int i=0;i<(int)selres.size();i++)if(selres[i]){selr[res_rec[i]]^=1;for(int j:res_hist[i])selp[j]^=1;}
 for(auto it=insert_order.rbegin();it!=insert_order.rend();++it)if(selp[*it]){selr[pivot_rec[*it]]^=1;for(int j:histories[*it])selp[j]^=1;}
 std::ofstream f(path);int k=0;for(int i=0;i<(int)records.size();i++)if(selr[i]){auto r=records[i];f<<r[0]<<" "<<r[1]<<" "<<r[2]<<"\n";k++;}return k;
}
