// Generate an instrumented copy of the pinned #96 augmented solver.
// Usage: node this.js input.cpp output.cpp
function instrument(src){
 let s=src;
 const replace=(a,b,count=1)=>{if(s.split(a).length-1!==count)throw Error("Unexpected upstream source shape: "+a.slice(0,120));s=s.split(a).join(b)};
 replace("int dim,qdim,qwords,words;vector<Bits> labvec,squares;vector<vector<int>> supports;",`int dim,qdim,qwords,words;vector<Bits> labvec,squares;vector<vector<int>> supports;
static ofstream certificate_log;
static size_t certificate_rows=0;
void certificate_header(int n){
 const char *path=getenv("CROWN_CERT_LOG");
 if(!path)throw runtime_error("set CROWN_CERT_LOG to a new output path");
 certificate_log.open(path,ios::out|ios::trunc);
 if(!certificate_log)throw runtime_error("cannot open certificate log");
 certificate_log<<"CROWN96 "<<n<<" "<<dim<<"\\n";
 for(const auto &v:labvec){
   certificate_log<<"L "<<hex;
   if(v.empty())certificate_log<<0;
   else {
     certificate_log<<v.back();
     for(size_t k=v.size()-1;k>0;--k)
       certificate_log<<setw(16)<<setfill('0')<<v[k-1];
   }
   certificate_log<<dec<<"\\n";
 }
 certificate_log.flush();
 if(!certificate_log)throw runtime_error("cannot write certificate header");
}
void certificate_row(const vector<int>&e){
 certificate_log<<"R";
 for(int f:e)certificate_log<<" "<<f;
 certificate_log<<"\\n";
 if(++certificate_rows%256==0)certificate_log.flush();
 if(!certificate_log)throw runtime_error("cannot write certificate row");
}
`);
 replace("keep.push_back(e);return true;","keep.push_back(e);certificate_row(e);return true;",2);
 replace('bool killed(){return zero(red(ce,target));}','bool killed(){return ab.rank==ab.n-dim && zero(red(ce,target));}');
 replace('bool exact=!(argc>2&&string(argv[2])=="--subset");','bool exact=true;if(argc>2&&string(argv[2])=="--subset")throw runtime_error("certificate mode requires exact closure");');
 replace('int extra;assert(!(f>>extra));','int extra;assert(!(f>>extra));certificate_header(n);');
 return s;
}
const fs=require('fs');if(process.argv.length!==4)throw Error('usage: node instrument.js upstream.cpp generated.cpp');fs.writeFileSync(process.argv[3],instrument(fs.readFileSync(process.argv[2],'utf8')),{flag:'wx'});
