"""Explicit voltage certificate for the full Sylow 2 subgroup of the SL2(4) crown.

Python 3.13.5, NumPy 2.3.5. Run from repository root:
    python3 Lucchini/Research/sylow_voltage_certificate.py
No GAP library enumeration, Lean claim, or external files.
"""
import base64
import hashlib
import zlib
from collections import Counter

import numpy as np

# Digits 0,1,2,3 encode F4 with alpha=2 and alpha^2=3.
# Matrix entries packed row-major, two bits each.
MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
I, U = 65, 69
IDENTITY = (0, I)
GENS = [(I,I),(16,I),(32,I),(128,I),(0,U),(0,73)]

CERTIFICATE = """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"""

def mat(a,b):
    x=[(a>>(2*i))&3 for i in range(4)]
    y=[(b>>(2*i))&3 for i in range(4)]
    return sum((MUL[x[2*i]][y[j]]^MUL[x[2*i+1]][y[2+j]])<<(2*(2*i+j))
               for i in range(2) for j in range(2))

def det(a):
    x=[(a>>(2*i))&3 for i in range(4)]
    return MUL[x[0]][x[3]]^MUL[x[1]][x[2]]

def prod(a,b):
    return (a[0]^mat(a[1],b[0]),mat(a[1],b[1]))

def forbidden(q):
    q2=prod(q,q)
    return prod(q2,q2)==IDENTITY and not(q[1]==I and det(q[0]))

def build():
    G=[IDENTITY]; ix={IDENTITY:0}; parent=[(-1,-1)]
    for i,g in enumerate(G):
        for k,s in enumerate(GENS):
            v=prod(g,s)
            if v not in ix:
                ix[v]=len(G); G.append(v); parent.append((i,k))
    assert len(G)==1024
    assert all(prod(g,g)==IDENTITY for g in GENS)
    nxt=np.array([[ix[prod(g,s)] for s in GENS] for g in G],dtype=np.int32)
    tree=set(parent[1:])
    coords=[(i,k) for i in range(len(G)) for k in range(len(GENS)) if (i,k) not in tree]
    return G,ix,parent,nxt,coords

def verify():
    G,ix,parent,nxt,coords=build(); N=len(G); d=len(GENS)
    data=zlib.decompress(base64.b64decode(CERTIFICATE))
    assert hashlib.sha256(data).hexdigest()=="1874a14b9d25cc64c0234c046a348880ab492abfcb45c9d989563bb18e455e34"
    cert=data.decode()
    assert len(cert)==len(coords)==5121
    chi=np.zeros((N,d),dtype=np.int32)
    for p,c in zip(coords,cert):
        assert c in "0123"
        chi[p]=int(c)
    hs=sorted(set(h for w,h in G)); hi={h:i for i,h in enumerate(hs)}
    action=np.array([[mat(h,w) for w in range(256)] for h in hs],dtype=np.int32)
    hmul=np.array([[hi[mat(h,j)] for j in hs] for h in hs],dtype=np.int32)
    enc=np.array([[ix[(w,h)] for h in hs] for w in range(256)],dtype=np.int32)
    gw=np.array([w for w,h in G]); gh=np.array([hi[h] for w,h in G])
    def tr(q):
        w,h=q; k=hi[h]
        return enc[w^action[k,gw],hmul[k,gh]]
    count=Counter()
    for q in G:
        if not forbidden(q): continue
        q2=prod(q,q); q3=prod(q2,q)
        norm=(chi+chi[tr(q)]+chi[tr(q2)]+chi[tr(q3)])%4
        pot=np.zeros(N,dtype=np.int32)
        for u,(v,k) in enumerate(parent[1:],1):
            pot[u]=(pot[v]+norm[v,k])%4
        assert np.all((pot[nxt]-pot[:,None]-norm)%4==0),q
        assert pot[ix[q]]==0,q
        count[1 if q==IDENTITY else 2 if q2==IDENTITY else 4]+=1
    x=nxt[0,0]; assert nxt[x,0]==0
    v=2*(chi[0,0]+chi[x,0])%4; assert v==2
    assert count=={1:1,2:123,4:720}
    print("Verified forbidden q by order",dict(count),"edge equations",sum(count.values())*N*d,"target voltage",v)
    return G,ix,parent,nxt,chi

if __name__=="__main__":
    verify()
