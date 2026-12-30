"""Independent finite Fourier certificate for the 60 by 12 domain. Python 3.10+.
No FFT, tolerance, group rank bound, or assumption of binary uniqueness.
Run from the folder containing A.txt and B.txt. See GUIDE.md for the proof.
"""
from pathlib import Path
from math import prod
from collections import deque
from itertools import product
from functools import cache

W,H=60,12
G=tuple(product(range(W),range(H)))
zero=(0,0)
def add(a,b):return ((a[0]+b[0])%W,(a[1]+b[1])%H)
def sub(a,b):return ((a[0]-b[0])%W,(a[1]-b[1])%H)
def grid(tag):
    raw=Path(tag+'.txt').read_text().splitlines()
    assert len(raw)==12 and all(len(s)==60 and set(s)<={'0','1'} for s in raw)
    return {(x,y):int(raw[y][x]) for x,y in G}
def ternary(delta):
    f={}
    for x,y in G:
        j=x%2+2*(y%2)
        b=[x//2,y//2,x//2+y//2+delta,0][j]%2
        u=[x%3,y%3,x%5,2][j]
        f[x,y]=1+(-1)**b*((u==0)-(u==1))
    return f
def count(f,shape):
    return sum(prod(f[add(g,h)] for h in shape) for g in G)
def fitnr(f,g):
    return sum(all(f[p]==g[add(p,t)] for p in G) for t in G)
def divide(a,b):
    assert b[-1]==1
    a=list(a);q=[0]*(len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b);q[k]=a[-1]
        for j,u in enumerate(b):a[k+j]-=q[k]*u
        assert a.pop()==0
    return tuple(q),tuple(a)
@cache
def phi(n):
    poly=(-1,)+(0,)*(n-1)+(1,)
    for d in range(1,n):
        if n%d==0:
            poly,rem=divide(poly,phi(d))
            assert not any(rem)
    return poly
def dft(f):
    # chi_(a,b)(x,y)=zeta_60**(a*x+5*b*y). Sign convention is immaterial.
    F={}
    terms=[(x,y,v) for (x,y),v in f.items() if v]
    for s in G:
        a,b=s
        u=[0]*W
        for x,y,v in terms:u[(a*x+5*b*y)%W]+=v
        rem=divide(u,phi(W))[1]
        if any(rem):F[s]=rem
    return F
def signed_difference(F,J):
    assert F.keys()==J.keys()
    diff=[]
    for s,x in F.items():
        if J[s]==x:continue
        assert J[s]==tuple(-v for v in x)
        diff.append(s)
    return set(diff)
def first_split(S,neg):
    # BFS on frequencies with one sign bit. A path to (zero,1) is a
    # zero-sum product whose Fourier sign differs for the two signals.
    q=deque([(zero,0)]);dist={(zero,0):0}
    while q:
        p,x=q.popleft()
        if (p,x)==(zero,1):return dist[p,x]
        for t in S:
            e=(add(p,t),x^(t in neg))
            if e not in dist:
                dist[e]=dist[p,x]+1;q.append(e)
    return None

class SmallBasis:
    # Row lattice via exact Euclidean reduction. Keep a triangular basis with
    # one positive pivot per occupied column. No rational saturation.
    def __init__(self,n):
        self.rows={};self.n=n
    def insert(self,v):
        while v:
            i=min(v)
            if v[i]<0:v={k:-y for k,y in v.items()}
            p=self.rows.get(i)
            if p is None:
                self.rows[i]=v;return
            if v[i]<p[i]:
                self.rows[i],v=v,p
                p=self.rows[i]
            q=v[i]//p[i]
            for k,x in p.items():
                z=v.get(k,0)-q*x
                if z:v[k]=z
                else:v.pop(k,None)
    def index(self):
        if len(self.rows)!=self.n:return None
        return prod(p[i] for i,p in self.rows.items())
def phases(S,stop):
    # A variable for every support frequency. For each group element keep
    # one shortest decomposition into support elements, represented by IDs.
    S=sorted(S);n=len(S)
    path={zero:()};q=deque([zero])
    while q:
        p=q.popleft()
        for i,t in enumerate(S):
            y=add(p,t)
            if y not in path:
                path[y]=path[p]+(i,);q.append(y)
    T=len(path)
    assert T==720
    rel=[set() for _ in range(stop+1)]
    for p,u in path.items():
        for i,t in enumerate(S):
            v=path[add(p,t)];cost=len(u)+len(v)+1
            if cost>stop:continue
            z={}
            for j in u+(i,):z[j]=z.get(j,0)+1
            for j in v:z[j]=z.get(j,0)-1
            key=tuple(sorted((j,w) for j,w in z.items() if w))
            if key:rel[cost].add(key)
    L=SmallBasis(n);out={}
    for k in range(1,stop+1):
        for row in sorted(rel[k]):L.insert(dict(row))
        ind=L.index()
        if ind:assert ind%T==0
        if k>=3:out[k]=ind
    return out
def compare(name,A,B,stop):
    assert fitnr(A,A)==1 and fitnr(B,B)==1 and fitnr(A,B)==0
    F=dft(A);J=dft(B);S=set(F)
    neg=signed_difference(F,J);split=first_split(S,neg)
    assert split==stop
    data=phases(S,stop)
    print(name,'support',len(S),'changed signs',len(neg),'first difference',split)
    print('phase counts by order (None means infinitely many)',data)
    assert data[stop-1]>=2*len(G)
    return data
def main():
    assert phi(60)==(1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1)
    A,B=grid('A'),grid('B')
    data=compare('binary',A,B,6)
    assert data=={3:1440,4:1440,5:1440,6:720}
    six=[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2)]
    assert [count(M,six) for M in [A,B]]==[9,10]
    print('binary 6-point direct counts',count(A,six),count(B,six))
    C,D=ternary(0),ternary(1)
    assert set(C.values())==set(D.values())=={0,1,2}
    # Private residue changes chosen to make three reads in each class
    # sample residues 0,0,1 plus a common unknown offset.
    test=[(0,0),(0,4),(4,0),(1,0),(5,0),(1,4),(0,1),(0,5),(16,1)]
    assert len(set(test))==9
    print('nine distinct site direct product sums',count(C,test),count(D,test))
    assert abs(count(C,test)-count(D,test))==8
    assert compare('ternary',C,D,9)=={3:None,4:None,5:None,6:1440,7:1440,8:1440,9:720}
    print('All finite Fourier checks passed.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    main()
