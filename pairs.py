"""Second approach for 6 x 6. Test all sums of pairs mod 2 and mod 3.
Independent of row-lattice, shortest paths, and the finite index counts.
Assumes the fourth-moment argument and the units of Q(sqrt(-3)).
"""
from collections import Counter
from itertools import product,combinations_with_replacement
from supports import orbit_reps
from remaining import binary
def rank(M,p):
    base={}
    for row in M:
        r=list(row)
        while True:
            i=next((i for i,a in enumerate(r) if a%p),None)
            if i is None:break
            if i not in base:
                base[i]=[a*pow(r[i],-1,p)%p for a in r];break
            r=[(a-r[i]*b)%p for a,b in zip(r,base[i])]
    return len(base)
def check(U):
    # Represent the 2-sylow group by two separate bits. The final
    # two coordinates live in F3. Store both signs of each frequency.
    S=[]
    for w,(x,y) in zip(U,[(0,0),(1,0),(0,1),(1,1),(1,2)]):
        for q in range(4):
            if (w>>q)&1:
                for a in ([1,2] if x or y else [1]):
                    S.append((q%2,q//2,(a*x)%3,(a*y)%3))
    assert len(set(S))==len(S) and S[0]==(0,0,0,0)
    pairs={};rels=[]
    for i,j in combinations_with_replacement(range(len(S)),2):
        v=tuple((a+b)%p for a,b,p in zip(S[i],S[j],[2,2,3,3]))
        k,l=pairs.setdefault(v,(i,j))
        if (i,j)==(k,l):continue
        r=[0]*len(S);r[i]+=1;r[j]+=1;r[k]-=1;r[l]-=1
        rels.append(r[1:])
    n=len(S)-1
    T=list(zip(*S[1:]))
    if n==0:return True
    if n-rank(rels,3)!=rank(T[2:],3):return False
    # The entire kernel over F2 must be in the span of characters
    # and sign flips for individual nonzero odd lines.
    D=list(T[:2])
    for u,v in [(1,0),(0,1),(1,1),(1,2)]:
        D.append([int((x or y)!=0 and (x*v-y*u)%3==0) for a,b,x,y in S[1:]])
    # A row added to D with nonzero dot against a vector in D^perp
    # need not be an obstruction. Instead use the dimension formula
    # dim(D intersect ker R) = dim D - dim R(D).
    image=[[sum(a*b for a,b in zip(r,d))%2 for d in D] for r in rels]
    return n-rank(rels,2)==rank(D,2)-rank(image,2)
def main():
    total=unresolved=orbits=0
    dim=Counter()
    cases=[]
    for U,num in orbit_reps():
        total+=num
        if not check(U):
            unresolved+=num;orbits+=1
            n=U[0].bit_count()+2*sum(x.bit_count() for x in U[1:])
            dim[n]+=1;cases.append(U)
    assert total==524288
    print('second pass: excess phase space for',unresolved,'supports,',orbits,'orbits')
    print('exceptional dimensions and counts',sorted(dim.items()))
    print('free-bit assignments to test',sum((1<<n)*v for n,v in dim.items()))
    assert (unresolved,orbits)==(456,7) and dim=={7:1,8:1,9:2,10:3}
    for U in cases:
        fs=binary(U)
        if fs:raise AssertionError((U,fs[0]))
    print('All exceptions eliminated by exact binary feasibility tests.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    main()
