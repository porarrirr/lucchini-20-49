"""Second elimination order, with exact reconstruction of the positive membership certificate."""
import crown_global_induced as g
from crown_sylow_mod4 import add,neg

class Certified(g.Global):
    def __init__(self,L):
        self.original=[];self.oproof={};self.eproof={};self.reported=False
        super().__init__(L)
    def record(self,a):
        i=len(self.original);self.original.append(a);return (1<<i,0)
    def eadd(self,v,proof=None):
        if proof is None:proof=self.record((0,v))
        while v:
            p=(v&-v).bit_length()-1
            if p not in self.even:
                self.even[p]=v;self.eproof[p]=proof;return
            v^=self.even[p];proof=add(proof,neg(self.eproof[p]))
    def add(self,a):
        l,h=a;self.count+=1;proof=self.record(a)
        while l:
            p=(l&-l).bit_length()-1
            if p not in self.odd:
                self.odd[p]=(l,h);self.oproof[p]=proof
                self.eadd(l,(0,proof[0]));return
            L,H=self.odd[p]
            l,h=add((l,h),neg((L,H)))
            proof=add(proof,neg(self.oproof[p]))
        self.eadd(h,proof)
    def contains_even(self,v):
        target=v;proof=(0,0)
        while v:
            p=(v&-v).bit_length()-1
            if p not in self.even:return False
            v^=self.even[p];proof=add(proof,self.eproof[p])
        if target and not self.reported:
            result=(0,0);terms=0
            l,h=proof
            for i in g.support(l|h):
                r=self.original[i];c=((l>>i)&1)+2*((h>>i)&1)
                for _ in range(c):result=add(result,r)
                terms+=1
            assert result==(0,target)
            print('CERTIFICATE verified by direct sum:',terms,'nonzero coefficients among',len(self.original),'input rows',flush=True)
            self.reported=True
        return True
if __name__=='__main__':
    g.Global=Certified
    g.main()
