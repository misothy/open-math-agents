#!/usr/bin/env python3
"""Independent full-decoder enumeration, exact LP certificates, special case tests."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json
from scipy.optimize import linprog
import numpy as np

stats=Counter()
def B(n,h):
    a,u=divmod(n,h)
    return (h-u)*a*(a-1)+u*a*(a+1)
def catalog(r,h,alpha):
    if h==1:
        return {(F(r-t,r),F(t,r),F(alpha*t,r)) for t in range(r+1)}
    return {(F(r-t,r),F(v*(v-1)+B(t-v,h-1)+(r-t)*v,r*(r-1)),F(alpha*v,r))
            for t in range(r+1) for v in range(t//h+1)}
def one_sided(r,h,alpha):
    if not alpha: return F(B(r,h),r*(r-1))
    if h==1:return F(1)
    if h>r:return F(0)
    def c(t):return F(t*(t-1)+B(r-t,h-1),r*(r-1))
    for t in range(r//h+1):
        if c(t)<=F(t,r):
            if t==0:return F(0)
            w=(c(t-1)-F(t-1,r))/(c(t-1)-c(t)+F(1,r))
            return (t-1+w)/r
    raise AssertionError('no crossing')

def solve(points,cap=None):
    # Exact certificate for optimum max of coordinates, optionally fixing an upper bound on FNR.
    points=sorted(set(points)); n=len(points)
    cs=np.array(points,dtype=float).T
    A=np.column_stack([cs,[-1.,-1.,-1.]])
    rhs=[0.,0.,0.]
    if cap is not None:
        # FNR bounded separately; only false-positive coordinates minimized
        A[0,-1]=0.; rhs[0]=float(cap)
    res=linprog([0.]*n+[1.],A_ub=A,b_ub=rhs,A_eq=[[1.]*n+[0.]],b_eq=[1.],bounds=[(0,None)]*n+[(None,None)],method='highs')
    assert res.success,res.message
    toF=lambda x:F(float(x)).limit_denominator(10**8)
    p=[toF(x) for x in res.x[:-1]]; z=toF(res.x[-1]); lam=[-toF(x) for x in res.ineqlin.marginals]; mu=toF(res.eqlin.marginals[0]);
    assert all(x>=0 for x in p+lam) and sum(p)==1
    costs=[sum(w*x[j] for w,x in zip(p,points)) for j in range(3)]
    assert all(costs[j]<=z for j in range(3) if j!=0 or cap is None)
    if cap is not None:assert costs[0]<=cap
    assert sum(lam if cap is None else lam[1:])==1
    assert all(sum(a*b for a,b in zip(lam,x))>=mu for x in points)
    assert z==mu-(lam[0]*cap if cap is not None else 0),(z,mu,lam,cap)
    stats['exact_lp_certificates']+=1;stats['dual_inequalities']+=n
    return z

def costs(r,alpha,e,d):
    # decoder d[message] is a bitmask of accepted Bob labels.
    tp=fp=ip=0
    for j in range(r):
        mask=d[e[j]]; hit=(mask>>j)&1
        tp+=hit; fp+=mask.bit_count()-hit
    if alpha: ip=d[e[r]].bit_count()
    return F(r-tp,r),F(fp,r*(r-1)),F(ip,r)

def run():
    for r in range(2,7):
      for h in range(1,min(4,r+2)):
       for alpha in (0,1):
        compact=catalog(r,h,alpha); by_t={t:[x for x in compact if x[0]==F(r-t,r)] for t in range(r+1)}
        seen=set()
        for e in product(range(h),repeat=r+alpha):
            stats['encoders']+=1
            for accept in range(1<<r):
                d=[0]*h
                for i in range(r):
                    if (accept>>i)&1:d[e[i]]|=1<<i
                c=costs(r,alpha,e,d);seen.add(c)
                assert any(all(a<=b for a,b in zip(x,c)) for x in by_t[accept.bit_count()])
                stats['normalized_decoders']+=1
            if r<=3:
                for d in product(range(1<<r),repeat=h):
                    c=costs(r,alpha,e,d)
                    assert any(all(a<=b for a,b in zip(x,c)) for x in by_t[r-int(c[0]*r)])
                    stats['full_decoders']+=1
        assert compact<=seen,(r,h,alpha,compact-seen)
        stats['attainable_catalog_points']+=len(compact)
        assert solve(compact)==solve(seen)
        for cap in (F(0),F(1,5),F(1,2),F(1)):
            assert solve(compact,cap)==solve(seen,cap)
        assert solve(compact,F(0))==one_sided(r,h,alpha)
        stats['exhaustive_models']+=1
    for r in range(2,36):
        for h in set([1,2,min(3,r),max(1,r-1),r,r+1]):
            for alpha in (0,1):
                points=catalog(r,h,alpha)
                assert solve(points,F(0))==one_sided(r,h,alpha)
                z=solve(points)
                if h==1:assert z==F(1,2)
                if h>=r+alpha:assert z==0
                if alpha and h==r:
                    assert z==F(2,r*(r+3))
                    assert all(r*f+F(r*(r-1),2)*c+r*i>=1 for f,c,i in points)
                    stats['triangle_support_checks']+=len(points)
                    for cap in (F(0),F(1,3*r),F(1,2*r),F(1,r),F(2,r)):
                        # With FNR cap f, optimum common false-positive cap.
                        assert solve(points,cap)==max(F(0),F(2,r*(r+1))*(1-r*cap))
                        stats['triangle_asymmetric_checks']+=1
                stats['larger_models']+=1
    # Exact optimal weights in the balanced h=r case, including very large r.
    for r in (2,3,7,10,100,1000,1000000):
        delta=F(2,r*(r+3)); p=r*delta; q=p; z=1-p-q
        assert min(p,q,z)>=0
        assert p/r==q/r==z*F(2,r*(r-1))==delta
        stats['large_exact_witnesses']+=1
    # Negative control: simply replacing perfect-completeness error by e/(1+e)
    # misses the stronger optimum; dropping a correct label is selectively useful.
    assert F(2,2*(2+3)) < F(1,3)/(1+F(1,3))
    stats['negative_controls']+=1
    print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':run()
