"""Small binary subspaces and a lower-bound example on the 6 by 6 grid."""
from fractions import Fraction
from itertools import product,combinations
from math import prod
from supports import line,test
cases={(3,0,0,5,6):2,(3,0,0,5,9):2,(3,0,0,6,10):2,(7,0,1,2,4):3}
def spatial_rows(j):
    # Coordinates in F2^2 x F3^2, self-dual by the ordinary dot products.
    a,x,y=j//9,j//3%3,j%3
    out=[]
    for s in range(36):
        b,u,v=s//9,s//3%3,s%3
        t=(x*u+y*v)%3
        sign=(-1)**((a&b).bit_count())
        out.append((sign*(2,-1,-1)[t],sign*(0,1,-1)[t]))
    return out
rows=[spatial_rows(i) for i in range(36)]
def support(f):
    return frozenset(i for i,row in enumerate(rows) if any(sum(x[j]*b for x,b in zip(row,f)) for j in range(2)))
def binary(pat):
    S={s for s in range(36) if pat[line[s//3%3,s%3]]>>(s//9)&1}
    U=[]
    for j in range(36):
        if j not in S:
            U.extend([list(map(Fraction,col)) for col in zip(*rows[j])])
    piv=[]
    for i in range(36):
        k=len(piv)
        j=next((j for j in range(k,len(U)) if U[j][i]),None)
        if j is None:continue
        U[k],U[j]=U[j],U[k]
        U[k]=[x/U[k][i] for x in U[k]]
        for j in range(len(U)):
            if j!=k and U[j][i]:U[j]=[x-U[j][i]*v for x,v in zip(U[j],U[k])]
        piv.append(i)
    free=[i for i in range(36) if i not in piv]
    assert len(free)==len(S)
    candidates=[]
    for vals in product([0,1],repeat=len(free)):
        f=[0]*36
        for i,x in zip(free,vals):f[i]=x
        for j,i in enumerate(piv):
            t=-sum(U[j][u] for u in free if f[u])
            if t not in (0,1):break
            f[i]=int(t)
        else:
            sub=support(f)
            assert sub<=S
            if sub==S:candidates.append(tuple(f))
    return candidates
def witness():
    # Work in standard coordinates mod 6 for both axes.
    G=list(product(range(6),repeat=2))
    def shift(s,t):return ((s[0]+t[0])%6,(s[1]+t[1])%6)
    toggles={(0,0),(0,1),(1,2)}
    A={(x,y) for x,y in G if (x<3)^((x%3,y) in toggles)}
    B={(-x%6,-y%6) for x,y in A}
    assert len(A)==18 and all({shift(s,t) for s in A}!=B for t in G)
    def cnt(X,U):return sum(all(shift(s,t) in X for t in U) for s in X)
    for k in [0,1,2]:
        for U in combinations(G[1:],k):assert cnt(A,U)==cnt(B,U)
    U=next(U for U in combinations(G[1:],3) if cnt(A,U)!=cnt(B,U))
    print('reflected pair ties through three, splits at',((0,0),)+U,cnt(A,U),cnt(B,U))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    witness()
    for pat,i in cases.items():
        assert test(pat)[4]==i
        fs=binary(pat)
        print('exception',pat,'exact binary functions',len(fs))
        assert not fs
