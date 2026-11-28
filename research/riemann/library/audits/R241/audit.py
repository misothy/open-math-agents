"""Independent R241 finite tests. Standard library only."""
from itertools import product, combinations
from functools import lru_cache
import random

def compact(n, pairs):
    a,b=n,n+1
    H=[(-(a+1),-(b+1))]
    for j,(l,r) in enumerate(pairs):
        z=n+2+j
        A,B,L,R,Z=[i+1 for i in (a,b,l,r,z)]
        H.extend([(-A,-L,Z),(-A,L,-Z),(-B,-R,Z),(-B,R,-Z),(A,B,-Z)])
    return H

def sat(F,x):
    return all(any(x[abs(l)-1]==(l>0) for l in c) for c in F)

def ext(n,pairs,x):
    return [x+(a,b)+tuple((a and x[l]) or (b and x[r]) for l,r in pairs) for a,b in [(0,0),(1,0),(0,1)]]

def pairing(n):
    return [(i,min(i+1,n-1)) for i in range(0,n,2)]

def edges(F):
    return {tuple(sorted((i,j))) for c in F for i,j in combinations(set(abs(l)-1 for l in c),2)}

def treewidth(n,E):
    adj=[0]*n
    for a,b in E:
        adj[a]|=1<<b;adj[b]|=1<<a
    @lru_cache(None)
    def go(A):
        if not any(A): return 0
        best=n
        for i,S in enumerate(A):
            if not S: continue
            B=list(A);B[i]=0
            for j in range(n):
                if (S>>j)&1: B[j]=(B[j]|S)&~((1<<i)|(1<<j))
            best=min(best,max(S.bit_count(),go(tuple(B))))
        return best
    return go(tuple(adj))

def tw_case(n,E,pairs):
    H=compact(n,pairs); h=len(pairs)
    M={tuple(sorted((l,r))) for l,r in pairs if l!=r}
    actual=treewidth(n+2+h,E|edges(H)); base=treewidth(n,E|M)
    assert base+1<=actual<=max(base+2,4),(n,E,pairs,base,actual)
    a,b=n,n+1
    f={n+2+j:l for j,(l,r) in enumerate(pairs)}
    C={tuple(sorted((f.get(u,u),f.get(v,v)))) for u,v in E|edges(H) if a not in (u,v) and f.get(u,u)!=f.get(v,v)}
    assert E|M|{(i,b) for i in range(n)} <= C
    return actual-base

def closure_width(F,w):
    S={frozenset(c) for c in F if len(set(c))<=w}
    while True:
        if frozenset() in S:return True
        T=set(S)
        for c,d in combinations(S,2):
            for l in c:
                if -l in d:
                    r=(c-{l})|(d-{-l})
                    if len(r)<=w:T.add(r)
        if T==S:return False
        S=T

def main():
    rng=random.Random(241); sem=sets=ret=graphs=width=0; gaps={}
    for n in range(0,5):
        X=list(product((0,1),repeat=n)); pairs=pairing(n); H=compact(n,pairs); h=len(pairs)
        fib={x:set(ext(n,pairs,x)) for x in X}
        for x in X:
            got={x+y for y in product((0,1),repeat=h+2) if sat(H,x+y)}
            assert got==fib[x] and len(got)==3;sem+=2**(h+2)
            assert sat(H,x+(0,)*(h+2));ret+=1
        masks=list(product((0,1),repeat=n+h+2))
        sample=range(1,1<<len(X)) if n<=3 else [rng.randrange(1,1<<len(X)) for _ in range(100)]
        for m in sample:
            A=set().union(*(fib[x] for i,x in enumerate(X) if m>>i&1))
            for d in masks[1:]:
                assert any(tuple(a^b for a,b in zip(x,d)) not in A for x in A)
            sets+=1
    for n in range(1,5):
        ps=list(combinations(range(n),2));pairs=pairing(n)
        for m in range(1<<len(ps)):
            E={e for j,e in enumerate(ps) if m>>j&1};gap=tw_case(n,E,pairs);gaps[gap]=gaps.get(gap,0)+1;graphs+=1
    for _ in range(50):
        n=rng.randrange(2,7); order=list(range(n));rng.shuffle(order)
        pairs=[(order[i],order[min(i+1,n-1)]) for i in range(0,n,2)]
        E={e for e in combinations(range(n),2) if rng.random()<.35};gap=tw_case(n,E,pairs);gaps[gap]=gaps.get(gap,0)+1;graphs+=1
    pool=[(a,b) for a in (1,-1) for b in (2,-2)]
    for m in range(16):
        G=[c for i,c in enumerate(pool) if m>>i&1]
        for w in range(3):
            assert closure_width(G,w)==closure_width(G+compact(2,[(0,1)]),w);width+=1
    A=set(ext(2,[(0,0)],(0,0))+ext(2,[(0,0)],(0,1)))
    d=(0,1,0,0,0); assert {tuple(a^b for a,b in zip(x,d)) for x in A}==A
    print(dict(local_assignments=sem,zero_retractions=ret,nonempty_truth_sets=sets,exact_treewidth_pairs=graphs,width_budget_comparisons=width,treewidth_gaps=gaps,negative_control='passed'))

if __name__=='__main__':main()
