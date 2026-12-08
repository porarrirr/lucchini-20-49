#define main cover_main
#include "cyclic_transfer_cover.cpp"
#undef main
int main(){mt19937 rng(20261208);for(int n=1;n<=5;n++)for(int trial=0;trial<200;trial++){Basis B(n);set<int> span={0};int mask=(1<<(2*n))-1;auto add4=[&](int a,int b){int r=0;for(int i=0;i<n;i++)r|=(((a>>(2*i))+(b>>(2*i)))&3)<<(2*i);return r;};auto row=[&](int a){Row r(B.words);for(int j=0;j<n;j++)for(int c=0;c<((a>>(2*j))&3);c++)r.set(j,1);return r;};for(int k=0;k<8;k++){int x=rng()&mask;Row r=row(x);B.reduce(r,true);auto old=span;for(int a:old){for(int c=0;c<3;c++){a=add4(a,x);span.insert(a);}}for(int a=0;a<=mask;a++){Row t=row(a);assert(B.reduce(t,false)==bool(span.count(a)));}assert(span.size()==(1ull<<(2*B.units+B.evens)));}}cout<<"1000 trials: all memberships after each of 8 additions passed\n";}
