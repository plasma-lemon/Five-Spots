"""Stress the actual zero-sum relations in selected higher ranks.
No binary feasibility assumption. Saturation by translations and odd-column
signs is checked at the claimed threshold. Dimensions are prime powers."""
from itertools import product
from math import gcd,lcm,prod
from random import Random
from collections import deque
from adversary import SmallBasis
from supports import rank

def experiment(P,O,seed):
    # Select cyclic subgroups rather than individual frequencies. Favour
    # sparse supports with the same odd coordinate used in several orbits.
    rng=Random(seed);D=P+O;d=len(P);N=lcm(*D)
    U=[k for k in range(1,N) if gcd(k,N)==1]
    Z=(0,)*len(D)
    def mult(s,k):return tuple(k*x%m for x,m in zip(s,D))
    def add(s,t):return tuple((x+y)%m for x,y,m in zip(s,t,D))
    chosen=[Z]
    cols=[tuple(rng.randrange(m) for m in O) for _ in range(2)]
    for h in range(d+1+seed%3):
        t=tuple(rng.randrange(m) for m in P)
        o=cols[h%2] if seed%2 or h>=len(O) else tuple(rng.randrange(m) for m in O)
        if h==d and seed%3==0:
            t=tuple(sum(c[i] for c in chosen)%m for i,m in enumerate(P))
        chosen.append(t+o)
    S=sorted({mult(s,k) for s in chosen for k in U})
    n=len(S)
    # All sign characters on the generated subgroup, including those that
    # do not extend as signs to the ambient group. Enumerate dependencies
    # by following paths and keeping only parity of the coefficients.
    path={Z:()};q=deque([Z]);limit=2*d+2
    while q:
        p=q.popleft()
        for i,s in enumerate(S):
            t=add(p,s)
            if t not in path:
                path[t]=path[p]+(i,);q.append(t)
    # Column = exact odd coordinate modulo inversion. A flip shared by
    # +o and -o preserves conjugation. Leave the zero column unchanged.
    cols={}
    for i,s in enumerate(S):
        o=min(s[d:],mult(s,-1)[d:])
        if any(o):cols.setdefault(o,len(cols))
    m=[1<<cols[min(s[d:],mult(s,-1)[d:])] if any(s[d:]) else 0 for s in S]
    def mask(w):
        u=0
        for i in w:u^=m[i]
        return u
    masks={s:mask(w) for s,w in path.items()}
    full=set();short=set()
    rel=[set() for _ in range(limit+1)]
    for p,w in path.items():
        for i,s in enumerate(S):
            t=add(p,s);v=path[t]
            k=len(w)+1+len(v)
            row=masks[p]^m[i]^masks[t]
            full.add(row)
            if k>limit:continue
            short.add(row)
            r={}
            for j in w+(i,):r[j]=r.get(j,0)+1
            for j in v:r[j]=r.get(j,0)-1
            row=tuple(sorted((j,c) for j,c in r.items() if c))
            if row:rel[k].add(row)
    # All-cycle-consistent column flips are precisely characters. Compare
    # the upper count with |H| times the number of extra short solutions.
    expected=len(path) * (1<<(rank(full)-rank(short)))
    L=SmallBasis(n)
    for group in rel:
        for row in sorted(group):
            L.insert(dict(row))
            # Once the upper bound equals the explicit subgroup,
            # the other rows cannot change it.
            if L.index()==expected:return expected//len(path)
    raise AssertionError((P,O,seed,n,len(path),expected,L.index()))
def main():
    for P,O in [((4,8),(3,5)),((4,4),(5,7)),((2,2,4),(3,3,5)),
                ((2,2,4,4),(3,3)),((2,2,2,4,8),(3,)),((2,)*8,(3,))]:
        idx=[experiment(P,O,20261229+k) for k in range(12)]
        assert idx==[1]*12
        print('P',P,'O',O,'tests',len(idx),'all character counts matched')
    print('No unexplained phases in 72 mixed-order tests.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    main()
