"""Check the additional family on a common group. Exact raw product sums."""
from itertools import product,combinations_with_replacement
from math import prod
def a(u):return int(u==0)-int(u==1)
def local(q):
    # A query can flip a bit, and apply any residue shift s. Tabulate
    # all such multisets up to 3, including repeated offsets.
    options=list(product(range(q),[1,-1]))
    for k in [1,2,3]:
        total=asymmetric=0
        for queries in combinations_with_replacement(options,k):
            v=[sum(prod(1+t*b*a((u+s)%q) for s,t in queries)
                   for u in range(q)) for b in [1,-1]]
            total+=1;asymmetric+=int(v[0]!=v[1])
        print('modulus',q,'local reads',k,'cases',total,'bit-dependent',asymmetric)
        assert bool(asymmetric)==(k==3)
def global_pair(r,L):
    m=r+1
    assert L>max(2*m,5) and all(L%j for j in range(2,L))
    Q=[3]*r+[5]
    # Offsets given as selector, bits (always zero), and odd residues.
    W=[(i,(0,)*r,tuple(int(j==k) for j in range(m)))
       for i in range(m) for k in [-1,(i+1)%m,i]]
    assert len(W)==len(set(W))==3*m
    # Sum the uncentred nine, twelve, ... point products over the full group.
    sums=[0,0];seen=0
    for bits in product([0,1],repeat=r):
        for u in product(*(range(q) for q in Q)):
            for s in range(L):
                seen+=1
                for delta in [0,1]:
                    b=bits+((sum(bits)+delta)%2,)
                    val=1
                    for off,_,changes in W:
                        j=(s+off)%L
                        if j<m:
                            val*=1+(-1)**b[j]*a((u[j]+changes[j])%Q[j])
                            if not val:break
                    sums[delta]+=val
    assert seen==L*2**r*prod(Q) and sums[0]-sums[1]==(-1)**m*2**(r+1)
    print('rank',r,'sites',seen,'distinct probes',len(W),'raw sums',sums)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    for q in [3,5]:local(q)
    for r,L in enumerate([7,7,11,11],1):global_pair(r,L)
