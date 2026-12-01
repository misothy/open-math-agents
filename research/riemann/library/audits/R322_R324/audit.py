#!/usr/bin/env python3
"""Exact matrix audit of integral Boolean-zeta similarity and Smith factors."""
from collections import Counter
from itertools import product
from math import comb, factorial, gcd, prod
import json
from sympy import Matrix, ZZ, factorint
from sympy.matrices.normalforms import smith_normal_form

def C(n,k):return comb(n,k) if 0<=k<=n else 0

def factors(m,r,s=1):
    if r==0:return [1]*(1<<m)
    if s==0 or r>m:return []
    out=[]
    for i in range(m-r+1):
        t=min(i,m-i-r); k=t+r
        for j in range(t+1):
            out.extend([abs(s)**r*factorial(r)*C(k-j,t-j)]*(C(m,j)-C(m,j-1)))
    return out

def nmat(m,s):
    return Matrix(1<<m,1<<m,lambda t,u: s**((int(t)^int(u)).bit_count()) if t!=u and int(t)&int(u)==int(u) else 0)

def phi(m,s):
    cols=[]
    for u in range(1<<m):
        d={0:1}
        for i in range(m):
            if not (u>>i)&1:continue
            v={1<<i:1}
            for j in range(i):
                v.update({a|(1<<j):b*s for a,b in list(v.items())})
            e={}
            for a,b in d.items():
                for c,z in v.items():
                    if not a&c:e[a|c]=e.get(a|c,0)+b*z
            d=e
        cols.append(d)
    return Matrix(1<<m,1<<m,lambda t,u:cols[int(u)].get(int(t),0))

def canonical(ds):
    out=[1]*len(ds)
    ps={p for d in set(ds) for p in factorint(d)}
    for p in ps:
        v=[]
        for d in ds:
            a=0
            while d%p==0:d//=p;a+=1
            v.append(a)
        for i,a in enumerate(sorted(v)):out[i]*=int(p)**a
    return out

def actual_snf(A):
    D=smith_normal_form(A,domain=ZZ)
    return [abs(int(D[i,i])) for i in range(D.rows) if D[i,i]]

def mod_kernel_exponent(A,p,a):
    mod=p**a; B=[[int(x)%mod for x in row] for row in A.tolist()]; n=len(B); total=0
    def val(x):
        if x==0:return a
        v=0
        while x%p==0:x//=p;v+=1
        return v
    for k in range(n):
        v,i,j=min((val(B[i][j]),i,j) for i in range(k,n) for j in range(k,n))
        if v==a:return total+a*(n-k)
        B[k],B[i]=B[i],B[k]
        for row in B:row[k],row[j]=row[j],row[k]
        d=p**v; unit=B[k][k]//d
        inv=pow(unit,-1,mod)
        for l in range(k,n):B[k][l]=B[k][l]*inv%mod
        assert B[k][k]==d
        for i in range(k+1,n):
            assert B[i][k]%d==0
            q=B[i][k]//d
            for j in range(k,n):B[i][j]=(B[i][j]-q*B[k][j])%mod
        total+=v
    return total

def run():
    counts=Counter(); examples={}
    for m in range(7):
        N=1<<m
        U=Matrix(N,N,lambda t,u:int(int(t)&int(u)==int(u) and (int(t)^int(u)).bit_count()==1))
        for s in (-3,-1,0,1,2,4):
            P=phi(m,s); A=nmat(m,s)
            assert all(P[i,i]==1 for i in range(N)); assert all(P[i,j]==0 for i in range(N) for j in range(i+1,N))
            assert A*P==P*(s*U); counts['integral_intertwiners']+=1
            power=Matrix.eye(N)
            for r in range(m+2):
                ds=factors(m,r,s); actual=actual_snf(power)
                assert actual==canonical(ds),(m,s,r,actual,canonical(ds)); counts['exact_smith_forms']+=1
                for p,a in ((2,1),(2,2),(2,3),(3,2),(5,2)):
                    mod=p**a
                    expected=mod**(N-len(ds))*prod(gcd(mod,d) for d in ds)
                    from_snf=mod**(N-len(actual))*prod(gcd(mod,d) for d in actual)
                    assert expected==from_snf; counts['smith_kernel_size_checks']+=1
                    if m<=5 and s in (1,2,-3):
                        assert p**mod_kernel_exponent(power,p,a)==expected
                        counts['independent_prime_power_eliminations']+=1
                if m<=2 and s in (1,2,4):
                    for mod in (2,3,4,6):
                        expected=mod**(N-len(ds))*prod(gcd(mod,d) for d in ds)
                        rows=power.tolist(); actual_count=0
                        for v in product(range(mod),repeat=N):
                            actual_count+=all(sum(int(c)*x for c,x in zip(row,v))%mod==0 for row in rows)
                            counts['explicit_kernel_vectors']+=1
                        assert actual_count==expected;counts['brute_kernel_sizes']+=1
                power=power*A
        if m>=1:
            for M in range(2,17):
                for s in (-3,1,2,4):
                    order=M//gcd(M,s)
                    assert s*order%M==0 and all(s*q%M for q in range(1,order))
                    counts['order_checks']+=1
                    if m<=3:
                        B=nmat(m,s)+Matrix.eye(N); P=Matrix.eye(N); identity=Matrix.eye(N)
                        for q in range(1,order+1):
                            P=(P*B).applyfunc(lambda x:int(x)%M)
                            assert (P==identity)==(q==order)
                        counts['direct_matrix_order_checks']+=1
                    power=Matrix.eye(N); A=nmat(m,s); seen=None
                    for r in range(1,m+2):
                        power=power*A
                        if all(int(x)%M==0 for x in power):seen=r;break
                    predicted=next(r for r in range(1,m+2) if r>m or s**r*factorial(r)%M==0)
                    assert seen==predicted;counts['nilpotence_index_checks']+=1
    for m,r,s,M in [(3,1,1,4),(5,2,1,8),(6,3,2,12)]:
        ds=factors(m,r,s);examples[f'{m},{r},{s},{M}']={'rank_Q':len(ds),'kernel_size':str(M**((1<<m)-len(ds))*prod(gcd(M,d) for d in ds)),'diagonal_multiplicities':dict(sorted(Counter(ds).items()))}
    assert 2 in factors(3,1) and len(factors(3,1))==5
    counts['negative_controls']=1
    print(json.dumps({'counts':dict(sorted(counts.items())),'examples':examples},sort_keys=True))
if __name__=='__main__':run()
