#!/usr/bin/env python3
"""Exact rational stopping frontiers: actual messages vs destructive leftist heap."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from random import Random
import json

class Node:
    def __init__(self,l,c):
        assert l>0
        self.l=l; self.c=c; self.s=c/l; self.a=self.b=None; self.rank=1

def rank(t): return t.rank if t else 0

def meld(a,b,st):
    st['meld_calls']+=1
    if not a:return b
    if not b:return a
    st['heap_comparisons']+=1
    if a.s<b.s:a,b=b,a
    a.b=meld(a.b,b,st)
    if rank(a.a)<rank(a.b):a.a,a.b=a.b,a.a
    a.rank=rank(a.b)+1
    return a

def frontier(children,cost,P,st):
    """children: (heap, total mass, total cost), disjoint ownership."""
    h=None; L=R=Q(0)
    for t,l,r in children:
        h=meld(h,t,st);L+=l;R+=r
    assert 0<=L<=P
    if L==P and R<=cost:return h,L,R
    while h and (L==P or (cost-R)/(P-L)<=h.s):
        L-=h.l;R-=h.c;h=meld(h.a,h.b,st);st['pops']+=1
    assert L<P and cost>=R
    h=meld(h,Node(P-L,cost-R),st);st['inserts']+=1
    return h,P,cost

def extract(t):
    stack=[t]; pairs=[]
    while stack:
        x=stack.pop()
        if x:
            pairs.append((x.s,x.l,x.c));stack.extend([x.a,x.b])
    out=[(Q(0),Q(0))]
    for s,l,c in sorted(pairs):
        a,b=out[-1]
        if len(out)>1 and (b-out[-2][1])/(a-out[-2][0])==s:out.pop()
        out.append((a+l,b+c))
    return out

def hull(points):
    by={}
    for a,b in points:by[a]=min(by.get(a,b),b)
    out=[]
    for a,b in sorted(by.items()):
        while len(out)>=2:
            x,y=out[-2];u,v=out[-1]
            if (v-y)*(a-u)<(b-v)*(u-x):break
            out.pop()
        out.append((a,b))
    return out

def run_game(q,d,m,rng,st):
    poly={p:rng.randrange(q) for p in product(range(d+1),repeat=m)}
    def ev(xs):return sum(c*prodmod(xs,p,q) for p,c in poly.items())%q
    coeffs=list(product(range(q),repeat=d+1))
    msgs=[(v,(v[0]+sum(v))%q,tuple(sum(c*pow(x,i,q) for i,c in enumerate(v))%q for x in range(q))) for v in coeffs]
    # honest polynomial computed by direct monomial sum over Boolean suffixes; verify evaluation independently.
    def honest(h):
        i=len(h);co=[0]*(d+1)
        for p,c in poly.items():
            v=c*prodmod(h,p[:i],q)
            for e in p[i+1:]:v*=2 if e==0 else 1
            co[p[i]]=(co[p[i]]+v)%q
        for x in range(q):
            assert sum(c*pow(x,j,q) for j,c in enumerate(co))%q==sum(ev(h+(x,)+s) for s in product(range(2),repeat=m-i-1))%q
            st['honest_checks']+=1
        return tuple(co)
    def rec(h,P):
        i=len(h)
        if i==m:
            truth=ev(h);return [Q(v!=truth) for v in range(q)],{Q(0):Q(0)},(None,Q(0),Q(0)),1
        raw=[rng.randrange(4) for _ in range(q)]
        if not any(raw):raw[0]=1
        mu=[Q(x,sum(raw)) for x in raw]
        children=[rec(h+(x,),P*mu[x]) if mu[x] else None for x in range(q)]
        H=honest(h);truth=(H[0]+sum(H))%q
        B=[Q(1)]*q;C=Q(1)
        for v,s,vals in msgs:
            cost=sum(mu[x]*children[x][0][vals[x]] for x in range(q) if mu[x])
            B[s]=min(B[s],cost)
            if s==truth and v!=H:C=min(C,cost)
            st['actual_messages']+=1
        assert B[truth]==0
        false={B[v] for v in range(q) if v!=truth};assert len(false)==1
        weights=[mu[x]*next(iter({children[x][0][v] for v in range(q) if children[x][0][v]!=0}),Q(0)) if mu[x] else Q(0) for x in range(q)]
        # B=0 may hold for false states too; the nonzero set is then empty.
        tcost=[];hcost=[]
        for v,s,vals in msgs:
            if v==tuple([0]*(d+1)):continue
            c=sum(weights[x] for x in range(q) if vals[x])
            (tcost if s==0 else hcost).append(c)
        assert min(tcost)==C and min(hcost)==next(iter(false));st['support_checks']+=2
        # All deterministic first-deviation masses, using actual immediate message minimum.
        M={Q(0):Q(0)}
        for x in range(q):
            if not mu[x]:continue
            N={}
            for a,b in M.items():
                for u,v in children[x][1].items():
                    z=a+mu[x]*u;w=b+mu[x]*v;N[z]=min(N.get(z,w),w);st['antichain_pairs']+=1
            M=N
        M[Q(1)]=min(M.get(Q(1),C),C)
        ans=frontier([c[2] for c in children if c],P*C,P,st)
        exp=[(P*a,P*b) for a,b in hull(M.items())]
        assert extract(ans[0])==exp,(q,d,m,h,extract(ans[0]),exp)
        st['hull_checks']+=1;st['deterministic_masses']+=len(M)
        return B,M,ans,sum(c[3] for c in children if c)
    B,M,ans,leaves=rec((),Q(1));assert ans[1]==1;st['games']+=1

def prodmod(xs,ps,q):
    v=1
    for x,p in zip(xs,ps):v=v*pow(x,p,q)%q
    return v

def sharp(q,m,st):
    # Uniform internal nodes; leaf costs distinct, very small. Affine odd fields.
    n=q**(m-1);s=Q(q-1,q);cap=s**(m-1)/2;ix=0
    def rec(i,P):
        nonlocal ix
        if i==m-1:
            ix+=1;C=cap*ix/(n+1);B=1-C/(q-1)
            return B,frontier([],P*C,P,st)
        ch=[rec(i+1,P/q) for _ in range(q)]
        w=[B/q for B,_ in ch];B=sum(w)-max(w[x] for x in range(q) if x!=(q+1)//2);C=sum(w)-w[(q+1)//2]
        assert C>cap
        return B,frontier([a for _,a in ch],P*C,P,st)
    _,a=rec(0,Q(1));out=extract(a[0]);assert len(out)==n+1
    assert [((b-v)/(a-u)) for (u,v),(a,b) in zip(out,out[1:])]==[cap*i/(n+1) for i in range(1,n+1)]
    st['sharp_families']+=1;st['sharp_segments']+=n;st['max_segments']=max(st['max_segments'],n)

def main():
    st=Counter();rng=Random(355357)
    for q,d,m,count in [(2,1,3,30),(2,2,3,30),(3,1,3,25),(3,2,2,45),(3,3,2,30),(5,1,2,40),(5,2,2,35),(5,3,2,15)]:
        for _ in range(count):run_game(q,d,m,rng,st)
    for q,m in [(3,i) for i in range(1,9)]+[(5,i) for i in range(1,6)]:sharp(q,m,st)
    assert st['pops']<=st['inserts']
    print(json.dumps(dict(sorted(st.items())),sort_keys=True))
if __name__=='__main__':main()
