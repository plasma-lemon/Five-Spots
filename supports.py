"""Exact support test for 6 by 6 grids. Standard library only, Python 3.10+.
Use with adversary.py. All ranks and indices use integer operations.
"""
from itertools import combinations_with_replacement,permutations,product
from collections import Counter,deque
from math import factorial,prod
from adversary import SmallBasis

def orbit_reps():
    # P = F2^2 with nonzero points 1,2,3;  O = F3^2 with four lines.
    # Verify the required action on O lines explicitly.
    acts=set()
    for a,b,c,d in product(range(3),repeat=4):
        if (a*d-b*c)%3:
            acts.add(tuple(line[((a*x+b*y)%3,(c*x+d*y)%3)] for x,y in directions[1:]))
    assert acts==set(permutations(range(1,5)))
    perms=[]
    for t in permutations([1,2,3]):
        v=(0,)+t
        assert all(v[x^y]==v[x]^v[y] for x,y in product(range(4),repeat=2))
        perms.append([sum(1<<v[i] for i in range(4) if m>>i&1) for m in range(16)])
    for U in combinations_with_replacement(range(16),4):
        size=24//prod(factorial(v) for v in Counter(U).values())
        for base in range(1,16,2):
            opts={(p[base],)+tuple(sorted(p[q] for q in U)) for p in perms}
            if (base,)+U==min(opts):
                yield (base,)+U,len(opts)*size

directions=[(0,0),(1,0),(0,1),(1,1),(1,2)]
line={((s*x)%3,(s*y)%3):i for i,(x,y) in enumerate(directions) for s in [1,-1]}
def idx(a,x,y):return a*9+(x%3)*3+y%3
plus=[[idx(u//9^v//9,u//3+v//3,u%3+v%3) for v in range(36)] for u in range(36)]
def rank(words):
    base={}
    for v in words:
        while v:
            i=v.bit_length()
            if i not in base:
                base[i]=v;break
            v^=base[i]
    return len(base)
def test(pattern):
    # One distinct variable for each nonzero frequency; handle inverses by relations.
    S=[s for s in range(1,36) if pattern[line[s//3%3,s%3]]>>(s//9)&1]
    C=[line[s//3%3,s%3] for s in S]
    path={0:()};q=deque([0])
    while q:
        p=q.popleft()
        for i,s in enumerate(S):
            v=plus[p][s]
            if v not in path:
                path[v]=path[p]+(i,);q.append(v)
    # Binary vector space of all column flips; omit the zero column.
    cols=[sum(1<<i for i,c in enumerate(C) if c==j) for j in range(1,5)]
    two=[sum(1<<i for i,s in enumerate(S) if s//9&b) for b in [1,2]]
    inter=rank(cols)+rank(two)-rank(cols+two)
    rel=[set() for k in range(7)]
    for p,u in path.items():
        for i,s in enumerate(S):
            v=path[plus[p][s]];k=len(u)+len(v)+1
            if k>6:continue
            z=Counter(u+(i,));z.subtract(v)
            row=tuple(sorted((j,w) for j,w in z.items() if w))
            if row:rel[k].add(row)
    L=SmallBasis(len(S));masks=set();res={}
    for k in range(1,7):
        for row in sorted(rel[k]):
            L.insert(dict(row));obstruction=0
            for j,w in row:
                if w&1 and C[j]:obstruction^=1<<C[j]
            masks.add(obstruction)
        if k<3:continue
        upper=L.index()
        known=len(path)*(1<<(rank(cols)-rank(masks)-inter))
        assert upper is None or upper%known==0
        # A star means infinitely many possible phase ratios.
        res[k]='*' if upper is None else upper//known
    return res

def main():
    from remaining import cases
    extra={}
    total=reps=0
    hist={k:Counter() for k in range(3,7)}
    samples={}
    for pat,size in orbit_reps():
        total+=size;reps+=1
        r=test(pat)
        if r[4] not in ('*',1):extra[pat]=r[4]
        for k,index in r.items():
            hist[k][index]+=size
            if index!=1:samples.setdefault(k,pat)
    print('support sets',total,'orbits',reps)
    assert total==2**19
    for k,H in hist.items():
        print('through order',k,'unresolved supports',total-H[1],'example',samples.get(k))
        print('quotient counts',sorted(H.items(),key=lambda p:str(p[0])))
    assert hist[6][1]==total
    assert extra==cases and hist[4]=={1:515552,'*':8520,2:144,3:72}

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    main()
