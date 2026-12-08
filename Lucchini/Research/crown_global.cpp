#define main local_main
#include "crown_exact.cpp"
#undef main
using Mat=array<int,4>;
int dot(int a,int b,int c,int d){return M[a][b]^M[c][d];}
Mat mm(Mat a,Mat b){return {dot(a[0],b[0],a[1],b[2]),dot(a[0],b[1],a[1],b[3]),dot(a[2],b[0],a[3],b[2]),dot(a[2],b[1],a[3],b[3])};}
int act(Mat a,int w){int out=0;for(int i=0;i<2;i++){int x=(w>>(4*i))&3,y=(w>>(4*i+2))&3;out|=(dot(a[0],x,a[1],y)|(dot(a[2],x,a[3],y)<<2))<<(4*i);}return out;}
int hm[60][60],ha[60][256],hi[60],I;vector<Mat> H;
int gm(int a,int b){return (hm[a>>8][b>>8]<<8)|((a&255)^ha[a>>8][b&255]);}
int gi(int a){int h=hi[a>>8];return (h<<8)|ha[h][a&255];}
bool gg(int a){return a>>8==I && M[a&3][(a>>6)&3]!=M[(a>>2)&3][(a>>4)&3];}
int main(int argc,char**argv){
 for(int a=0;a<4;a++)for(int b=0;b<4;b++){int x=a,y=b,z=0;while(y){if(y&1)z^=x;y>>=1;x<<=1;if(x&4)x^=7;}M[a][b]=z;}
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)for(int d=0;d<4;d++)if(dot(a,d,b,c)==1)H.push_back({a,b,c,d});
 auto id=[&](Mat h){return int(find(H.begin(),H.end(),h)-H.begin());};I=id({1,0,0,1});int e=I<<8;
 for(int i=0;i<60;i++){for(int j=0;j<60;j++)hm[i][j]=id(mm(H[i],H[j]));for(int j=0;j<256;j++)ha[i][j]=act(H[i],j);hi[i]=id({H[i][3],H[i][1],H[i][2],H[i][0]});}
 vector<int> g={e|65,id({0,1,1,1})<<8,id({0,1,1,2})<<8};int N=15360,d=3;
 assert(gm(g[0],g[0])==e);assert(gm(gm(g[1],g[1]),g[1])==e);int v=e;for(int i=0;i<5;i++)v=gm(v,g[2]);assert(v==e);
 vector<int> el{e},idx(N,-1);idx[e]=0;vector<vector<int>> path(N);vector<array<bool,3>> tree(N),removed(N);vector<array<int,3>> eid(N);vector<array<vector<int>,3>> replace(N);
 for(size_t k=0;k<el.size();k++)for(int i=0;i<d;i++){int q=el[k],u=gm(q,g[i]);if(idx[u]<0){idx[u]=el.size();el.push_back(u);path[u]=path[q];path[u].push_back(i);tree[q][i]=true;}}assert(el.size()==N);
 for(int i=1;i<3;i++){vector<bool> seen(N);for(int q:el)if(!seen[q]){vector<int> cyc;int u=q;do{cyc.push_back(u);seen[u]=true;u=gm(u,g[i]);}while(u!=q);assert(cyc.size()==(i==1?3:5));int r=-1;for(int a:cyc)if(!tree[a][i]){r=a;break;}assert(r>=0);removed[r][i]=true;for(int a:cyc)if(a!=r)replace[r][i].push_back(a);}}
 int b=0;for(int q:el)for(int i=0;i<d;i++)eid[q][i]=tree[q][i]||removed[q][i]?-1:b++;assert(b==22529);Basis Z(b);
 vector<int> bad;for(int q:el){int q2=gm(q,q);if(gm(q2,q2)==e&&!gg(q))bad.push_back(q);}assert(bad.size()==3916);
 vector<int> reps;vector<bool> seen(N);for(int q:bad)if(!seen[q]){reps.push_back(q);for(int s:el)seen[gm(gm(s,q),gi(s))]=true;}
 auto bitstep=[&](Row &r,int j,int sign){if(j<0)return;U bit=U(1)<<(j%64);int k=j/64;if(sign==1){if(r.l[k]&bit)r.h[k]^=bit;}else{if(!(r.l[k]&bit))r.h[k]^=bit;}r.l[k]^=bit;};
 auto step=[&](Row&r,int q,int i,int sign){bitstep(r,eid[q][i],sign);if(removed[q][i])for(int a:replace[q][i])bitstep(r,eid[a][i],-sign);return gm(q,g[i]);};
 auto walk=[&](Row&r,int q,const vector<int>&w,int sign){for(int i:w)q=step(r,q,i,sign);return q;};
 auto make=[&](Task t){Row r(Z.n);int v=t.s;if(t.i<0){for(int j=0;j<4;j++)v=walk(r,v,path[t.q],1);assert(v==t.s);}else{for(int j=0;j<4;j++){int a=walk(r,v,path[t.u],1);step(r,a,t.i,1);walk(r,v,path[gm(t.u,g[t.i])],-1);v=gm(v,t.q);}assert(v==t.s);}return r;};
 Row target(Z.n);v=e;for(int j=0;j<4;j++)v=step(target,v,0,1);assert(v==e);for(auto a:target.l)assert(!a);assert(any_of(target.h.begin(),target.h.end(),[](U a){return a;}));
 deque<Task> pending;long long tested=0,seed=0;bool killed=false;
 auto process=[&](Task t){tested++;if(Z.add(make(t))){pending.push_back(t);if(Z.contains2(target.h))killed=true;}if(tested%10000==0)cout<<"progress "<<tested<<" "<<Z.ro<<" "<<Z.re<<" pending="<<pending.size()<<endl;};
 auto drain=[&](){while(!pending.empty()&&!killed){auto t=pending.front();pending.pop_front();for(int a:g){auto z=t;z.s=gm(a,t.s);process(z);if(killed)break;}}};
 cout<<"size="<<N<<" d="<<d<<" cycle rank="<<b<<" bad="<<bad.size()<<" conjugacy reps="<<reps.size()<<endl;
 // Nontrivial order-four reps first, which give odd relations.
 stable_sort(reps.begin(),reps.end(),[&](int a,int b){return (gm(a,a)!=e)>(gm(b,b)!=e);});
 for(int q:reps){if(q==e)continue;process({e,q,0,-1});seed++;drain();cout<<"power q="<<q<<" odd="<<Z.ro<<" even="<<Z.re<<" tested="<<tested<<endl;if(killed)break;}
 for(int q:reps){if(killed)break;if(q==e)continue;for(int u:el){if(killed)break;for(int i=0;i<d;i++)if(eid[u][i]>=0){process({e,q,u,i});seed++;drain();if(killed)break;}}cout<<"norm q="<<q<<" odd="<<Z.ro<<" even="<<Z.re<<" tested="<<tested<<endl;}
 cout<<(killed?"KILLED":"SURVIVES EXACT")<<" seed="<<seed<<" tested="<<tested<<" odd="<<Z.ro<<" even="<<Z.re<<" kernel C4^"<<b-Z.re<<" x C2^"<<Z.re-Z.ro<<endl;
}
