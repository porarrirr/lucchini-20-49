// Compile separately: g++ -O3 -std=c++17 crown_cycle_transfer_test.cpp -o /tmp/crown-test
#define main crown_research_main
#include "crown_cycle_transfer.cpp"
#undef main
int main(){
 mt19937 rng(2049);
 for(bool mixed:{false,true})for(int n=1;n<=5;n++){int N=1<<(2*n);for(int t=0;t<200;t++){
 Echelon E(n);vector<bool> span(N);span[0]=1;
 auto add=[&](int a,int b){int c=0;for(int i=0;i<n;i++)c|=(((a>>(2*i))+(b>>(2*i)))&3)<<(2*i);return c;};
 auto sp=[&](int a){Sparse s;for(int i=0;i<n;i++)if((a>>(2*i))&3)s.push_back({i,(a>>(2*i))&3});return s;};
 auto upd=[&](int a){auto old=span;for(int b=0;b<N;b++)if(old[b]){int c=b;for(int j=0;j<4;j++){span[c]=true;c=add(c,a);}}};
 unique_ptr<Mixed> M;
 if(mixed){for(int k=0;k<n-1;k++){int a=0;for(int j=0;j<n;j++)a|=(2*(rng()%2))<<(2*j);E.push(sp(a));upd(a);}M=make_unique<Mixed>(E);}
 for(int k=0;k<12;k++){int a=rng()%N;assert((M?M->push(sp(a)):E.push(sp(a)))==!span[a]);upd(a);
 for(int b=0;b<N;b++)assert((M?M->contains(sp(b)):E.contains(sp(b)))==span[b]);
 if(!M)assert(count(span.begin(),span.end(),true)==(1<<(2*E.units+E.evens)));
 }}}cout<<"2000 small exact module tests passed (seed 2049)\n";
}
