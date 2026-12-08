"""Independent small Z/4 elimination checks and F2 regular-module norm checks."""
from random import Random
from itertools import product
from crown_sylow_z4_induction import Z4Basis, plus, Z
from crown_sylow_binary_induction import Basis, mul, det, tr

def check_z4():
 rng=Random(2049)
 def enc(v):return sum((x&1)<<i for i,x in enumerate(v)),sum((x>>1)<<i for i,x in enumerate(v))
 for n in range(1,5):
  for trial in range(200):
   b=Z4Basis();S={Z}
   for _ in range(7):
    v=enc([rng.randrange(4) for i in range(n)]);before=v not in S;assert b.add(v)==before
    S|={plus(w,plus(v,v)) for w in list(S)};S|={plus(w,v) for w in list(S)}
    assert len(S)==2**sum(b.ranks())
    for v in map(enc,product(range(4),repeat=n)):assert (b.reduce(v)==Z)==(v in S)
 print('800 small Z4 elimination controls passed')

def check_norms():
 for c in [1,2]:
  n=256<<c;f=tr if c==1 else lambda x:x
  def pmul(x,y):return x^y^(f(det(x&15,y>>4&15))<<8)
  def act(u):return (u&3)^(u>>2)|(u&12)
  def alpha(x):return act(x&15)|(act(x>>4&15)<<4)|(x&~255)
  def gmul(x,y):return pmul(x&(n-1),alpha(y&(n-1)) if x&n else y&(n-1))|((x^y)&n)
  B=Basis();bad=[b for b in range(n,2*n) if gmul(b,b)];good=[g for g in range(n) if pmul(g,g)]
  for b in bad:
   for x in range(n):
    y=gmul(b,x);z=gmul(b,y);t=gmul(b,z)
    if x<z:B.add((1<<x)^(1<<y)^(1<<z)^(1<<t))
  assert all(not B.reduce(1^(1<<g)^(1<<gmul(g,g))^(1<<gmul(g,gmul(g,g)))) for g in good)
  assert (len(B.b),len(good))==((976,240) if c==1 else (1998,720))
  print('good norm ideal check',c,len(B.b),len(good))

if __name__=='__main__':check_z4();check_norms()
