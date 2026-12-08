// Optional exact two-stage quotient filter for the pinned #96 binary solver.
// Usage: node this.js input.cpp output.cpp
function instrumentBinary(src){
 let s=src;
 const replace=(a,b)=>{if(s.split(a).length!==2)throw Error("Unexpected upstream source shape: "+a);s=s.replace(a,b)};
 replace("vector<vector<int>> accepted;unique_ptr<Gauss> elim;bool impose(const vector<int>& e){vector<U> r(elim->words);",`vector<vector<int>> accepted;unique_ptr<Gauss> elim, quotient_elim;
vector<vector<U>> labels;
void activate_quotient(){
 int d=elim->n-elim->rank;quotient_elim=make_unique<Gauss>(d);
 int w=quotient_elim->words;labels.assign(elim->n,vector<U>(w));
 int j=0;
 for(int p=0;p<elim->n;++p){
   if(elim->piv[p].empty()){labels[p][j/64]^=1ULL<<(j%64);++j;continue;}
   for(size_t k=0;k<elim->piv[p].size();++k)for(U x=elim->piv[p][k];x;x&=x-1){
     int i=64*k+__builtin_ctzll(x);if(i==p)continue;assert(i<p);
     for(int t=0;t<w;++t)labels[p][t]^=labels[i][t];
   }
 }
 assert(j==d);cerr<<"QUOTIENT FILTER dimension="<<d<<"\\n";
}
bool impose(const vector<int>& e){
 if(quotient_elim){vector<U> projected(quotient_elim->words);for(int a:e)if(coord[a]>=0){const auto &v=labels[coord[a]];for(int k=0;k<quotient_elim->words;++k)projected[k]^=v[k];}if(!quotient_elim->add(move(projected)))return false;}
 vector<U> r(elim->words);`);
 replace("if(!elim->add(move(r)))return false;accepted.push_back(e);","if(!elim->add(move(r))){assert(!quotient_elim);return false;}accepted.push_back(e);");
 replace("for(int q:reps)transfer(q);","for(int q:reps){transfer(q);if(!quotient_elim)activate_quotient();}");
 return s;
}
const fs=require('fs');if(process.argv.length!==4)throw Error('usage: node quotient_filter.js upstream.cpp generated.cpp');fs.writeFileSync(process.argv[3],instrumentBinary(fs.readFileSync(process.argv[2],'utf8')),{flag:'wx'});
