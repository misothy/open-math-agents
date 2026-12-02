#!/usr/bin/env python3
"""Independent exact ranks, optimal protocol trees and balanced-hash minimax checks."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
import json, math, random
import numpy as np
from scipy.optimize import linprog
C=Counter()
def rank(A,p=None):
    B=[[F(x) if p is None else x%p for x in row] for row in A]; k=0
    for j in range(len(B[0])):
        t=next((i for i in range(k,len(B)) if B[i][j]),None)
        if t is None:continue
        B[k],B[t]=B[t],B[k]; a=B[k][j]; inv=1/a if p is None else pow(a,-1,p)
        B[k]=[x*inv if p is None else x*inv%p for x in B[k]]
        for i in range(k+1,len(B)):
            a=B[i][j]
            if a:B[i]=[x-a*y if p is None else (x-a*y)%p for x,y in zip(B[i],B[k])]
        k+=1
        if k==len(B):break
    return k
def check(A,r,a,b):
    C['matrix_instances']+=1
    for p in (None,2,3,5,7):
        assert rank(A,p)==r
        e=1 if r==0 else r+1 if a and b else r if a or b else r-int((r-1==0) if p is None else (r-1)%p==0)
        assert rank([[1-x for x in row] for row in A],p)==e
        C['rank_checks']+=2
    assert sum(all(x==0 for x in row) for row in A)>0 if a else all(any(row) for row in A)
    assert sum(all(x==0 for x in col) for col in zip(*A))>0 if b else all(any(col) for col in zip(*A))
def deg(E,n):
    out=[0]*n
    for u,v in E:out[u]+=1;out[v]+=1
    return tuple(out)
def subsets(E):return [tuple(e for j,e in enumerate(E) if mask>>j&1) for mask in range(1<<len(E))]
def graph_case(E,colors,n,b):
    X=subsets([e for e,c in zip(E,colors) if c==1]);Y=subsets([e for e,c in zip(E,colors) if c==2]);sx=[deg(x,n) for x in X]; sy=[deg(y,n) for y in Y]
    A=[[int(deg(x+y,n)==b) for y in Y] for x in X]
    sig=set(sx)&{tuple(t-v for t,v in zip(b,s)) for s in sy};r=len(sig)
    a=any(s not in sig for s in sx);bb=any(tuple(t-v for t,v in zip(b,s)) not in sig for s in sy)
    check(A,r,a,bb);C['graph_cases']+=1;C['graph_entries']+=len(X)*len(Y)
    # only boundary vertices can vary in a feasible signature
    I={v for e,c in zip(E,colors) if c==1 for v in e};J={v for e,c in zip(E,colors) if c==2 for v in e}
    assert r<=math.prod(b[v]+1 for v in I&J)

def canonical(r,a,b):return [[int(i==j and i<r) for j in range(r+b)] for i in range(r+a)]
def ceil_log(x):return (x-1).bit_length()
def depth(A):
    n,m=len(A),len(A[0]); rowbits=[sum(v<<j for j,v in enumerate(row)) for row in A]
    @lru_cache(None)
    def go(x,y):
        C['protocol_dp_states']+=1
        vals=[rowbits[i]&y for i in range(n) if x>>i&1]
        if all(v==0 for v in vals) or all(v==y for v in vals):return 0
        z=100
        for axis,k in enumerate((x,y)):
            v=(k-1)&k
            while v:
                if v&(k&-k):
                    p=max(go(v,y),go(k^v,y)) if axis==0 else max(go(x,v),go(x,k^v))
                    z=min(z,1+p);C['protocol_splits']+=1
                v=(v-1)&k
        return z
    return go((1<<n)-1,(1<<m)-1)
def rect_partition(A):
    n,m=len(A),len(A[0]); by=[[] for _ in range(n*m)]
    for x in range(1,1<<n):
        for y in range(1,1<<m):
            ids=[i*m+j for i in range(n) for j in range(m) if x>>i&1 and y>>j&1]
            if len({A[z//m][z%m] for z in ids})!=1:continue
            mask=sum(1<<z for z in ids)
            for z in ids:by[z].append(mask)
    @lru_cache(None)
    def go(mask):
        if not mask:return 0
        C['rectangle_dp_states']+=1
        i=(mask&-mask).bit_length()-1
        return 1+min(go(mask^v) for v in by[i] if v&mask==v)
    return go((1<<(n*m))-1)
def bal(n,m):
    h,u=divmod(n,m);return (m-u)*h*(h-1)+u*h*(h+1)
def frontier(r,m,a):
    if r==1:return F(int(a and m==1)),None
    if not a:return F(bal(r,m),r*(r-1)),None
    if m==1:return F(1),None
    if m>r:return F(0),None
    C0=lambda t:F(t*(t-1)+bal(r-t,m-1),r*(r-1))
    for t in range(r//m+1):
        x,y=C0(t),F(t,r)
        if x<=y:
            if t==0:return y,None
            prev=C0(t-1);w=(prev-F(t-1,r))/(prev-x+F(1,r))
            assert 0<=w<=1
            ans=F(t-1,r)+w/r
            # Exact dual: every pure partition's weighted costs >= ans.
            slope=x-prev;lam=F(1,r)/(F(1,r)-slope)
            assert 0<=lam<=1
            for u in range(r//m+1):
                assert lam*C0(u)+(1-lam)*F(u,r)>=ans
                C['exact_dual_constraints']+=1
            return ans,(t,w,lam)
    raise AssertionError('no crossing')
def hash_audit(r,m,a):
    # Enumerate every deterministic encoder and every invalid-label message.
    # Symmetrizing valid labels reduces each encoder to its mean pair and invalid error.
    opts=set()
    for lab in product(range(m),repeat=r):
        s=[lab.count(j) for j in range(m)];c=F(sum(z*(z-1) for z in s),r*(r-1)) if r>1 else F(0)
        for u in range(m) if a else [0]:
            opts.add((c,F(s[u],r) if a else F(0)));C['pure_encoder_choices']+=1
    # Independent exact enumeration of all extreme points in the convex hull:
    # pure points or intersections of line segments with x=y.
    ans=min(max(x,y) for x,y in opts)
    for (x,y),(z,w) in combinations(sorted(opts),2):
        if (x-y)*(z-w)<0:
            t=(x-y)/((x-y)-(z-w));ans=min(ans,(1-t)*x+t*z);C['exact_mixture_checks']+=1
    pred,cert=frontier(r,m,a);assert ans==pred,(r,m,a,ans,pred)
    # Additional direct floating LP over enumerated averaged costs.
    opts=sorted(opts);k=len(opts)
    sol=linprog([0]*k+[1],A_ub=[[float(x) for x,y in opts]+[-1],[float(y) for x,y in opts]+[-1]],b_ub=[0,0],A_eq=[[1]*k+[0]],b_eq=[1],bounds=[(0,None)]*(k+1),method='highs')
    assert sol.success and abs(sol.fun-float(pred))<1e-8
    C['hash_instances']+=1;C['independent_lp_checks']+=1

def run():
    E=[(0,2),(0,3),(1,2),(1,3)]
    for colors in product((1,2),repeat=4):
        for b in product(range(3),repeat=4):graph_case(E,colors,4,b)
    rng=random.Random(337339);E=[(i,j) for i in range(2) for j in range(2,5)]
    for colors in product(range(3),repeat=6):
        available=[e for e,c in zip(E,colors) if c];b=deg([e for e in available if rng.randrange(2)],5) if rng.randrange(2) else tuple(rng.randrange(3) for _ in range(5));graph_case(E,colors,5,b)
    for r in range(1,6):
        for a,b in product(range(2),repeat=2):
            A=canonical(r,a,b);check(A,r,a,b);leaves=r+ (r+int(a and b) if r>1 else int(bool(a or b))+int(a and b));assert depth(A)==ceil_log(leaves),(r,a,b,leaves)
            C['optimal_protocols']+=1
            if r<=3:assert rect_partition(A)==leaves;C['optimal_rectangle_partitions']+=1
    check([[0]],0,1,1);assert depth([[0]])==0
    for r in range(1,8):
        for m in range(1,5):
            for a in range(2):hash_audit(r,m,a)
    for r in range(2,101):
        for m in range(2,min(r+2,20)):
            ans,cert=frontier(r,m,1);assert ans>=frontier(r,m,0)[0];C['large_exact_frontiers']+=1
            if m==r:assert ans==F(2,r*(r+1));C['equal_alphabet_controls']+=1
    print(json.dumps(dict(sorted(C.items())),sort_keys=True))
if __name__=='__main__':run()
