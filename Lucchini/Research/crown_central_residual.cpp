// Exact membership in the normal closure inside a free class-two exp-4 group.
// Input is target followed by relators, via crown_word_lift.py --signed-chords.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U = uint64_t;
using Bits = std::vector<U>;
using Word = std::vector<int32_t>;
int top(const Bits& b, int k) {
  for (; k >= 0; --k)
    if (b[k]) return 64*k + 63 - __builtin_clzll(b[k]);
  return -1;
}
void toggle(Bits& b, int i) { b[i/64] ^= U(1) << (i%64); }
void add(Bits& a, const Bits& b) {
  assert(a.size() >= b.size());
  for (size_t i=0; i<b.size(); ++i) a[i] ^= b[i];
}
template<class F> void each(const Bits& a, F f) {
  for (size_t i=0; i<a.size(); ++i)
    for (U t=a[i]; t; t&=t-1) f(64*i+__builtin_ctzll(t));
}
Bits parity(const Word& w, int l) {
  Bits a(l);
  for (int x : w) toggle(a, std::abs(x)-1);
  return a;
}
struct Projection {
  int d, l; // d survivors; l limbs per projected parity
  std::vector<Bits> image;
  Projection(const std::vector<Bits>& odd, int dim): d(dim), l((d+63)/64) {
    int j=0;
    for (size_t i=0; i<odd.size(); ++i) {
      Bits p(l);
      if (odd[i].empty()) toggle(p,j++);
      else each(odd[i], [&](int k) { if (k != (int)i) add(p,image[k]); });
      image.push_back(std::move(p));
    }
    assert(j==d);
  }
  Bits evaluate(const Word& w) const {
    Bits a(l),hi(l),c((d+1)*l);
    for (int x : w) {
      const Bits& p=image[std::abs(x)-1];
      // Collect high-index letters from the accumulated word past low-index
      // letters of the new word. Negating a section also adds omega(p,p).
      for (int z=0; z<l; ++z) {
        U u = a[z] ^ (x<0 ? p[z] : 0);
        while (u) {
          int k=__builtin_ctzll(u), j=64*z+k;
          u &= u-1;
          U *row = c.data() + (j+1)*l;
          for (int i=0; i<z; ++i) row[i]^=p[i];
          row[z]^=p[z] & ((U(1)<<k)-1);
        }
      }
      for (int i=0; i<l; ++i) {
        hi[i] ^= (a[i] & p[i]) ^ (x<0 ? p[i] : 0);
        a[i] ^= p[i];
      }
    }
    assert(top(a,l-1)<0); // all input words are parity-zero after projection
    std::copy(hi.begin(),hi.end(),c.begin());
    return c;
  }
};
struct Central {
  std::vector<Bits> b;
  explicit Central(int n):b(n) {}
  bool reduce(Bits& v, bool insert) {
    int p=top(v,v.size()-1);
    while (p>=0) {
      if (b[p].empty()) {
        if (insert) {v.resize(p/64+1); b[p]=std::move(v);}
        return false;
      }
      add(v,b[p]); p=top(v,p/64);
    }
    return true;
  }
};

bool dot(const Bits& a, const Bits& b) {
  unsigned parity=0;
  for (size_t i=0; i<std::min(a.size(),b.size()); ++i)
    parity ^= __builtin_parityll(a[i]&b[i]);
  return parity;
}
void print_bits(std::ostream& out, const Bits& b) {
  for (U x:b) out << ' ' << std::hex << x;
  out << std::dec << '\n';
}
void dump_dual(const char* file, const Projection& p, const Central& span,
               const std::vector<Bits>& b, const std::vector<Bits>& central,
               const Bits& target) {
  int free = top(target,target.size()-1);
  assert(free>=0 && span.b[free].empty());
  Bits dual(target.size()), offset((b.size()+63)/64);
  for (size_t i=0; i<span.b.size(); ++i) {
    bool x = span.b[i].empty() ? i==(size_t)free : dot(span.b[i],dual);
    if (x) toggle(dual,i);
  }
  assert(dot(target,dual));
  std::ofstream out(file);
  if (!out) std::abort();
  out << "crown-central-dual-v1 " << p.d << ' ' << b.size() << '\n';
  for (int i=0; i<=p.d; ++i)
    print_bits(out,Bits(dual.begin()+i*p.l,dual.begin()+(i+1)*p.l));
  for (size_t i=0; i<b.size(); ++i) {
    bool x = !b[i].empty() && (dot(b[i],offset) ^ dot(central[i],dual));
    if (x) toggle(offset,i);
    out << x;
    print_bits(out,p.image[i]);
  }
}
int main(int argc,char**argv) {
  assert(argc==2 || argc==3 || argc==4);
  bool frame_only=argc==4 && std::string(argv[2])=="--frame";
  assert(argc!=4 || frame_only);
  // This implementation is for the documented little-endian format.
  static_assert(std::endian::native == std::endian::little);
  std::ifstream in(argv[1],std::ios::binary); assert(in);
  uint32_t n=0,len=0; in.read((char*)&n,4); assert(in && n>0 && n<=100000);
  std::vector<Word> words;
  while (in.read((char*)&len,4)) {
    assert(len<=1000000);
    Word w(len); in.read((char*)w.data(),4*len); assert(in);
    for (int x:w) assert(x != 0 && -(int)n <= x && x <= (int)n);
    words.push_back(std::move(w));
  }
  assert(in.eof() && in.gcount()==0 && !words.empty());
  const int l=(n+63)/64;
  std::vector<Bits> b(n), central(n);
  int rank=0;
  std::ofstream frame;
  if (frame_only) {frame.open(argv[3]); assert(frame);}
  for (size_t i=1; i<words.size(); ++i) {
    Bits a=parity(words[i],l);
    for (int p=top(a,l-1);p>=0;p=top(a,p/64)) {
      if (b[p].empty()) {
        a.resize(p/64+1);b[p]=std::move(a);++rank;
        if (frame_only) frame << (i-1) << '\n';
        break;
      }
      add(a,b[p]);
    }
  }
  int d=n-rank;
  if (frame_only) {std::cout << "FRAME rank " << rank << std::endl; return 0;}
  std::cout<<"Schreier generators "<<n<<"; odd rank "<<rank<<"; survivors "<<d<<std::endl;
  assert(d<1024); // avoid dense allocation if the input did not compress
  Projection p(b,d);
  Central span(64*(d+1)*p.l);
  Bits target_parity=parity(words[0],l);
  assert(top(target_parity,l-1)<0); // the fourth-power target case
  Bits target=p.evaluate(words[0]);
  if (top(target,target.size()-1)<0) {
    std::cout<<"KILLED after odd-generator elimination"<<std::endl;
    return 0;
  }
  for (auto& v:b) v.clear();
  int cr=0;
  for (size_t i=1; i<words.size(); ++i) {
    Bits a=parity(words[i],l),c=p.evaluate(words[i]);
    bool dependent=true;
    for (int j=top(a,l-1);j>=0;j=top(a,j/64)) {
      if (b[j].empty()) {
        a.resize(j/64+1);b[j]=std::move(a);central[j]=std::move(c);
        dependent=false; break;
      }
      add(a,b[j]);add(c,central[j]);
    }
    if (dependent && !span.reduce(c,true)) {
      ++cr;
      if (span.reduce(target,false)) {
        std::cout<<"KILLED at relator "<<i<<"; central rank "<<cr<<std::endl;
        return 0;
      }
    }
    if (i%10000==0) std::cout<<"rows "<<i<<"; central rank "<<cr<<std::endl;
  }
  assert(!span.reduce(target,false));
  if (argc==3) dump_dual(argv[2],p,span,b,central,target);
  std::cout<<"SURVIVES these kernel relators; central rank "<<cr<<std::endl;
  return 2;
}
