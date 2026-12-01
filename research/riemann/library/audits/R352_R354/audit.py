#!/usr/bin/env python3
"""R352-354: exact frontier scan, hierarchical contraction, order separations."""
from collections import Counter
from itertools import product, permutations
import json, random

class Semiring:
    def __init__(self, mode):
        self.mode=mode; self.zero=10**9 if mode=='min' else 0; self.one=0 if mode=='min' else 1
        if mode=='poly': self.zero={}; self.one={():1}
    def add(self,a,b):
        if self.mode=='min': return min(a,b)
        if self.mode=='bool': return bool(a or b)
        if self.mode=='poly':
            c=Counter(a);c.update(b);return dict(c)
        return (a+b)%self.mode if self.mode else a+b
    def mul(self,a,b):
        if self.mode=='min': return self.zero if self.zero in (a,b) else a+b
        if self.mode=='bool': return bool(a and b)
        if self.mode=='poly':
            c=Counter()
            for x,u in a.items():
                for y,v in b.items():
                    assert not ({i//2 for i in x}&{i//2 for i in y})
                    c[tuple(sorted(x+y))]+=u*v
            return dict(c)
        return (a*b)%self.mode if self.mode else a*b

def make(rng,n,d,order=None):
    if order is None: order=list(range(n));rng.shuffle(order)
    return (tuple(order),d,rng.randrange(d),set(i for i in range(d) if rng.randrange(2)),
            {v:tuple(tuple(rng.randrange(d) for s in range(d)) for b in range(2)) for v in order})

def accept(P,bits):
    order,d,s,F,tr=P
    for v in order:s=tr[v][bits[v]][s]
    return s in F

def oracle(A,B,W,R,stats):
    ans=R.zero;n=len(W)
    for bits in product(range(2),repeat=n):
        stats['oracle_assignments']+=1
        if accept(A,bits) and accept(B,bits):
            z=R.one
            for v,b in enumerate(bits):z=R.mul(z,W[v][b])
            ans=R.add(ans,z)
    return ans

def frontier_scan(A,B,W,R,stats):
    ao,da,sa,fa,at=A;bo,db,sb,fb,bt=B
    n=len(ao);pos={v:i for i,v in enumerate(bo)}
    processed=set();old=();D={(sa,()):R.one};peak=0;total=0
    for v in ao:
        i=pos[v];pred=i-1 if i else None;succ=i if i+1<n else None
        processed.add(v)
        new=tuple(sorted(set(old)^{e for e in (pred,succ) if e is not None}))
        if n<=8:assert new==tuple(e for e in range(n-1) if (bo[e] in processed)!=(bo[e+1] in processed))
        common=tuple(sorted(set(old)&set(new)));N={};peak=max(peak,len(new))
        assert len(common)+int(pred is not None)<=max(len(old),len(new))
        for shared in product(range(db),repeat=len(common)):
            h=dict(zip(common,shared))
            for p in (range(db) if pred is not None else (sb,)):
                for bit in (0,1):
                    q=bt[v][bit][p]
                    for a in range(da):
                        total+=1
                        if succ is None and q not in fb:continue
                        g=h.copy()
                        if pred is not None:g[pred]=p
                        if succ is not None:g[succ]=q
                        oldkey=(a,tuple(g[e] for e in old));newkey=(at[v][bit][a],tuple(g[e] for e in new))
                        term=R.mul(D.get(oldkey,R.zero),W[v][bit]);N[newkey]=R.add(N.get(newkey,R.zero),term)
                        stats['scan_mults']+=1
        D=N;old=new
    assert not old and total<=2*n*da*db**peak
    stats['scan_candidates']+=total;stats['max_cut']=max(stats['max_cut'],peak)
    out=R.zero
    for a in fa:out=R.add(out,D.get((a,()),R.zero))
    return out,peak

def tree_from(order):
    if len(order)==1:return order[0]
    k=len(order)//2;return (tree_from(order[:k]),tree_from(order[k:]))

def tree_contract(programs,tree,W,R,stats):
    # Distinct edge IDs for parallel edges; endpoints carry the program's width.
    edges={};local={};dims={}
    for h,(order,d,s,F,tr) in enumerate(programs):
        for i,v in enumerate(order):
            p=(h,i-1) if i else None;q=(h,i) if i+1<len(order) else None
            local[h,v]=(p,q,s,F,tr[v]);
            if q is not None:edges[q]=(v,order[i+1]);dims[q]=d
    def boundary(S):return tuple(e for e,(u,v) in edges.items() if (u in S)!=(v in S))
    def assignments(es):return product(*(range(dims[e]) for e in es))
    def run(T):
        if isinstance(T,int):
            S={T};es=boundary(S);D={}
            for val in assignments(es):
                g=dict(zip(es,val));z=R.zero
                for b in (0,1):
                    ok=True
                    for h in range(len(programs)):
                        p,q,s,F,tr=local[h,T];end=tr[b][s if p is None else g[p]]
                        if (end not in F if q is None else end!=g[q]):ok=False;break
                    if ok:z=R.add(z,W[T][b]);stats['leaf_adds']+=1
                D[val]=z;stats['leaf_entries']+=1
            return S,es,D,len(es),0
        L,eL,DL,wL,hL=run(T[0]);Q,eQ,DQ,wQ,hQ=run(T[1]);assert not L&Q
        S=L|Q;es=boundary(S);E=tuple(sorted(set(eL)|set(eQ)))
        assert 2*len(E)==len(eL)+len(eQ)+len(es)
        w=max(wL,wQ,len(es));assert len(E)<=3*w//2
        bins={}
        for val in assignments(E):
            g=dict(zip(E,val));k=tuple(g[e] for e in es)
            term=R.mul(DL[tuple(g[e] for e in eL)],DQ[tuple(g[e] for e in eQ)])
            bins.setdefault(k,[]).append(term);stats['tree_mults']+=1
        D={}
        for k,terms in bins.items():
            levels=0
            while len(terms)>1:
                stats['tree_adds']+=len(terms)//2
                terms=[R.add(terms[i],terms[i+1]) if i+1<len(terms) else terms[i] for i in range(0,len(terms),2)];levels+=1
            D[k]=terms[0]
            assert levels<=(len(set(eL)&set(eQ))*max(1,max(dims.values(),default=1).bit_length()))
            stats['max_sum_depth']=max(stats['max_sum_depth'],levels)
        stats['tree_joins']+=1;stats['max_join_edges']=max(stats['max_join_edges'],len(E))
        return S,es,D,w,1+max(hL,hQ)
    S,es,D,w,h=run(tree);assert S==set(range(len(W))) and not es
    stats['max_tree_width']=max(stats['max_tree_width'],w)
    return D[()],w,h

def minsegments(order):
    n=len(order);dp=[0]+[n]*n
    for j in range(1,n+1):
        for i in range(j):
            t=order[i:j]
            if all(a<b for a,b in zip(t,t[1:])) or all(a>b for a,b in zip(t,t[1:])):dp[j]=min(dp[j],dp[i]+1)
    return dp[-1]

def cutwidth(order,scan):
    S=set();peak=0
    for v in scan:
        S.add(v);peak=max(peak,sum((a in S)!=(b in S) for a,b in zip(order,order[1:])))
    return peak

def equality_pair(t):
    n=2*t;ao=tuple(range(n));bo=tuple(v for i in range(t) for v in (i,i+t))
    A=(ao,1,0,{0},{v:((0,),(0,)) for v in ao})
    # state 2 rejects forever; first of each pair loads bit, second checks equality.
    B=(bo,3,0,{0},{v:(((0,0,2),(1,1,2)) if v<t else ((0,2,2),(2,0,2))) for v in bo})
    return A,B

def rank_mod(M,p):
    M=[list(r) for r in M];r=0
    for j in range(len(M[0])):
        i=next((i for i in range(r,len(M)) if M[i][j]%p),None)
        if i is None:continue
        M[r],M[i]=M[i],M[r];a=pow(M[r][j]%p,-1,p);M[r]=[a*x%p for x in M[r]]
        for i in range(r+1,len(M)):
            b=M[i][j]%p
            if b:M[i]=[(x-b*y)%p for x,y in zip(M[i],M[r])]
        r+=1
        if r==len(M):break
    return r

def main():
    rng=random.Random(352354);stats=Counter()
    for n in range(1,8):
        for _ in range(16):
            A=make(rng,n,rng.randrange(1,4));B=make(rng,n,rng.randrange(1,4));order=list(range(n));rng.shuffle(order)
            for mode in (0,2,6,'bool','min'):
                R=Semiring(mode);W=[[rng.randrange(5) if mode=='min' else rng.randrange(-2,3) for b in (0,1)] for v in range(n)]
                if mode=='bool':W=[[bool(x%2) for x in row] for row in W]
                x=oracle(A,B,W,R,stats);y,c=frontier_scan(A,B,W,R,stats);z,w,h=tree_contract((A,B),tree_from(order),W,R,stats)
                assert x==y==z,(n,mode,x,y,z);stats['comparisons']+=2;stats['ring_'+str(mode)]+=1
                stats['random_cases']+=1
    # Full formal coefficient dictionaries using separate weight variables for both bits.
    for n in range(1,7):
        for _ in range(10):
            A=make(rng,n,2);B=make(rng,n,3);W=[[{(2*v+b,):1} for b in (0,1)] for v in range(n)];R=Semiring('poly')
            expected={tuple(2*v+b for v,b in enumerate(bits)):1 for bits in product(range(2),repeat=n) if accept(A,bits) and accept(B,bits)}
            y,_=frontier_scan(A,B,W,R,stats);z,_,_=tree_contract((A,B),tree_from(list(range(n))),W,R,stats)
            assert y==z==expected;stats['exact_polynomial_checks']+=2;stats['formal_coefficients']+=len(expected)*2
    for n in range(1,8):
        for bo in permutations(range(n)):
            c=cutwidth(bo,range(n));k=minsegments(bo);assert c<=2*k-1;stats['segment_bound_checks']+=1
    for t in (2,4,8,16,32,64,128):
        bo=tuple(v for i in range(t) for v in (2*i+1,2*i));assert cutwidth(bo,range(2*t))<=3;assert minsegments(bo)==t;stats['segment_separations']+=1
    for t in range(1,8):
        A,B=equality_pair(t);bits=list(product(range(2),repeat=t));M=[[int(accept(A,x+y) and accept(B,x+y)) for y in bits] for x in bits]
        assert M==[[int(i==j) for j in range(1<<t)] for i in range(1<<t)]
        for p in (2,3,5):assert rank_mod(M,p)==1<<t;stats['rank_checks']+=1
        stats['rank_entries']+=(1<<t)**2
    for t in (1,2,4,8,16,32,64,128):
        A,B=equality_pair(t)
        def group(lo,hi):
            if hi-lo==1:return (lo,lo+t)
            mid=(lo+hi)//2;return (group(lo,mid),group(mid,hi))
        R=Semiring(0);W=[[1,1] for v in range(2*t)];z,w,h=tree_contract((A,B),group(0,t),W,R,stats)
        assert z==2**t and w<=7 and cutwidth(B[0],A[0])==2*t-1
        stats['tree_separations']+=1;stats['max_separation_variables']=2*t
    # Parallel edges cannot be merged: both programs impose independent state coordinates.
    A,B=equality_pair(2);z,_,_=tree_contract((B,B),tree_from(list(range(4))),[[1,1]]*4,Semiring(0),stats);assert z==4;stats['parallel_control']+=1
    print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':main()
