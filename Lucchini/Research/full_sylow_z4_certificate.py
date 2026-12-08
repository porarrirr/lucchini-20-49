"""Exact certificate for the full Sylow subgroup of the SL2(4) crown.
Python stdlib only; no GAP or Lean dependency. All checks are over Z/4.
"""
import time
M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def mul(a,b):
    v,h=a&255,a>>8; w,k=b&255,b>>8
    return (v^w^M[h][(w>>2)&3]^(M[h][(w>>6)&3]<<4))|((h^k)<<8)
def good(a):
    if a>>8:return False
    x,y,u,v=[(a>>i)&3 for i in (0,2,4,6)]
    return M[x][v]^M[y][u]!=0

# Chunks in increasing h order; edge index j*1024+v.
def repeat(s):return [s]*4
zero=repeat("0")
a="ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000"
b="0ff00ff00ff00ff0ff00ff00ff00ff00f0f0f0f0f0f0f0f00000000000000000"
c="f0f0f0f0f0f0f0f00ff00ff00ff00ff0ff00ff00ff00ff000000000000000000"
d="aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000"
e="cccccccccccccccc6666666666666666aaaaaaaaaaaaaaaa0000000000000000"
f="5aa555aaa5a5aaaa5aa555aaa5a5aaaaf00fff000f0f0000f00fff000f0f0000"
g="0f0f96965555ccccc3c35a5a99990000f0f09696aaaacccc3c3c5a5a66660000"
h="99660ff03c3caaaaff0069965a5accccaa55c33c0f0f6666cc33a55a69690000"
def pack(chunks):
    return sum(int(s,16)<<(256*i) for i,s in enumerate(chunks))
LO=pack(repeat(a)+zero+zero+zero+repeat(b)+repeat(c))
HI=pack(zero+zero+zero+repeat(d)+[e,f,e,f]+[g,h,h,g])

def verify():
    N=1024; gens=[65,4,8,128,256,512]; d=len(gens); st=time.monotonic()
    nxt=[[mul(v,g) for v in range(N)] for g in gens]
    words=[None]*N; words[0]=(); queue=[0]
    for v in queue:
        for j in range(d):
            w=nxt[j][v]
            if words[w] is None:words[w]=words[v]+(j,);queue.append(w)
    assert len(queue)==N
    vals=[[((LO>>(j*N+v))&1)+2*((HI>>(j*N+v))&1) for v in range(N)] for j in range(d)]
    assert (LO|HI).bit_length()<=N*d
    def walk(v,word,weights):
        total=0
        for j in word:total+=weights[j][v];v=nxt[j][v]
        return v,total%4
    target=65
    assert good(target) and walk(0,words[target]*4,vals)==(0,2)
    B=[q for q in range(N) if not good(q)]
    assert len(B)==844
    for q in B:
        q2=mul(q,q);q3=mul(q2,q);assert mul(q3,q)==0
        for v in range(N):assert walk(v,words[q]*4,vals)==(v,0)
        tr=[[mul(r,v) for v in range(N)] for r in (0,q,q2,q3)]
        norm=[[sum(vals[j][row[v]] for row in tr)%4 for v in range(N)] for j in range(d)]
        pot=[walk(0,w,norm)[1] for w in words]
        for j in range(d):
            for v in range(N):assert (pot[v]+norm[j][v]-pot[nxt[j][v]])%4==0
    print("verified",N,"forbidden",len(B),"good",N-len(B),"power paths",N*len(B),"norm edges",N*d*len(B),"target 2","seconds",time.monotonic()-st)
if __name__=="__main__":
    verify()
