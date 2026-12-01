#!/usr/bin/env python3
"""Independent exact matrix and path audits of Boolean-lattice Jordan multiplicities."""
from collections import Counter
from math import comb
import json
import numpy as np
import sympy as sp

def multiplicities(m,p=0):
    c={1:1}
    for _ in range(m):
        d=Counter()
        for r,v in c.items():
            if p and r==p: d[r]+=2*v
            else:
                d[r+1]+=v
                if r>1:d[r-1]+=v
        c=dict(d)
    return c

def zeta(m):
    a=np.arange(1<<m,dtype=np.int64)
    return ((a[:,None]&a[None,:])==a[:,None]).astype(np.int64)

def next_power(m,arr,p=None):
    # Multiply by actual strict inclusion matrix N = Z-I using a butterfly.
    # Each iteration independently checked against direct multiplication for small m.
    out=arr.copy()
    for b in range(m):
        for s in range(1<<m):
            if not (s>>b)&1:out[s]+=out[s|(1<<b)]
        if p:out%=p
    out-=arr
    if p:out%=p
    return out

def rankmod(a,p):
    a=a.copy()%p; nr,nc=a.shape; r=0
    for col in range(nc):
        candidates=np.flatnonzero(a[r:,col])
        if not len(candidates):continue
        j=r+int(candidates[0]);a[[r,j]]=a[[j,r]]
        a[r]=(a[r]*pow(int(a[r,col]),-1,p))%p
        if r+1<nr:
            a[r+1:]=(a[r+1:]-a[r+1:,col,None]*a[r])%p
        r+=1
        if r==nr:break
    return r

def choose(m,i):return comb(m,i) if 0<=i<=m else 0

def main():
    stats=Counter(); primes=(2,3,5,7,11,13)
    for m in range(9):
        z=zeta(m); N=z-np.eye(1<<m,dtype=np.int64)
        signs=np.array([(-1)**s.bit_count() for s in range(1<<m)],dtype=np.int64)
        mu=np.array([[(-1)**(t.bit_count()-s.bit_count()) if s&t==s else 0 for t in range(1<<m)] for s in range(1<<m)],dtype=np.int64)
        assert np.array_equal(mu,signs[:,None]*z*signs[None,:]); assert np.array_equal(mu@z,np.eye(1<<m,dtype=np.int64));stats['mobius_inverse_checks']+=1
        J=np.array([[1]],dtype=np.int64)
        for _ in range(m):J=np.kron(J,[[1,1],[0,1]])
        assert np.array_equal(J,z);stats['tensor_matrix_checks']+=1
        for p in primes:
            c=multiplicities(m,p); arr=np.eye(1<<m,dtype=np.int64)
            assert sum(r*v for r,v in c.items())==1<<m
            for a in range(1,max(c)+2):
                b=next_power(m,arr,p)
                if m<=5:
                    assert np.array_equal(b,N@arr%p);stats['direct_power_checks']+=1
                arr=b
                actual=(1<<m)-rankmod(arr,p)
                expected=sum(min(a,r)*v for r,v in c.items())
                assert actual==expected,(m,p,a,actual,expected)
                stats['modular_power_rank_checks']+=1
            stats['modular_matrices']+=1
        if m<=5:
            c=multiplicities(m);arr=np.eye(1<<m,dtype=np.int64)
            for a in range(1,max(c)+2):
                arr=next_power(m,arr)
                assert (1<<m)-sp.Matrix(arr.tolist()).rank()==sum(min(a,r)*v for r,v in c.items());stats['rational_power_rank_checks']+=1
    for m in range(41):
        c=multiplicities(m)
        assert sum(c.values())==comb(m,m//2)
        assert sum(r*v for r,v in c.items())==1<<m
        for r in range(1,m+2):
            d=m-r+1;expected=0 if d%2 else choose(m,d//2)-choose(m,d//2-1)
            assert c.get(r,0)==expected;stats['ballot_multiplicity_checks']+=1
    for p in primes+(17,19,23,29,31):
        for m in range(2*p+8):
            c=multiplicities(m,p);d=sum(c.values());ref=comb(m,m//2)
            assert d>=ref
            if m<2*p-1:assert d==ref
            if m==2*p-1:assert d==ref+1
            assert p*d-(1<<m)==sum((p-r)*v for r,v in c.items())
            stats['threshold_and_dimension_checks']+=1
    # Exhaustive walk oracle: modular walk absorbs at p with both signs, 0 kills.
    for m in range(13):
        for p in (2,3,5,7):
            counts=Counter();plain=0
            for bits in range(1<<m):
                r=s=1
                for b in range(m):
                    step=1 if bits>>b&1 else -1
                    if r>0 and r!=p:r+=step
                    if s>0:s+=step
                if r>0:counts[r]+=1
                if s>0:plain+=1
                stats['explicit_walks']+=1
            assert dict(counts)==multiplicities(m,p)
            assert plain==comb(m,m//2);stats['walk_distribution_checks']+=1
    assert sum(multiplicities(3,2).values())==4!=comb(3,1);stats['negative_controls']+=1
    print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':main()
