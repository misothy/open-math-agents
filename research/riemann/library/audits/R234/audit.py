"""Finite audit of sharp sum-check soundness and rigidity (no asymptotic claims)."""
from itertools import product
from fractions import Fraction
from math import prod
from random import Random
import json
from pathlib import Path

def operations(q, irr=None):
    if irr is None: return lambda a,b:(a+b)%q, lambda a,b:a*b%q
    def mul(a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a&q:a^=irr
        return c
    return lambda a,b:a^b,mul

def root_counts(q,d,irr):
    add,mul=operations(q,irr); maxima=[-1]*q; checked=0
    for c in product(range(q),repeat=d+1):
        if not any(c):continue
        def ev(x):
            v=0
            for a in reversed(c):v=add(mul(v,x),a)
            return v
        delta=add(ev(0),ev(1));roots=sum(ev(x)==0 for x in range(q))
        maxima[delta]=max(maxima[delta],roots);checked+=1
    e=0 if irr is not None and d==1 else d
    assert maxima==[e]+[d]*(q-1)
    return checked,maxima

def main():
    coeffs=0;rows=[];cases=0
    for q,irr,cap in [(2,3,1),(3,None,2),(4,7,3),(5,None,4),(7,None,4),(8,11,4)]:
        for d in range(1,cap+1):
            n,r=root_counts(q,d,irr);coeffs+=n;rows.append(dict(q=q,d=d,max_zero_endpoint=r[0],max_nonzero_endpoint=min(r[1:]),polynomials=n))
        for m in range(1,5):
            for ds in product(range(1,cap+1),repeat=m):
                k=Fraction(1); ks=[]
                for d in reversed(ds):
                    e=0 if irr is not None and d==1 else d
                    ks.append(Fraction(q-e,q)*k);k*=Fraction(q-d,q)
                assert min(ks)>=k
                a=Fraction(0)
                for d in reversed(ds):a=max(Fraction(t,q)+Fraction(q-t,q)*a for t in range(d+1))
                assert a==1-k
                cases+=1
    rng=Random(234);trees=0
    def sample(q,ds,b):
        if not ds:return int(not b),0,1
        d,*tail=ds;N=q**len(ds)
        if rng.randrange(8)==0:return N,N,N
        wrong=not b or bool(rng.randrange(2))
        e=d if not b or q not in (2,4,8) or d!=1 else 0
        flags=[True]*rng.randrange(e+1) if wrong else [True]*q
        flags+=[False]*(q-len(flags));rng.shuffle(flags)
        children=[sample(q,tail,c) for c in flags]
        return sum(c[0] for c in children),N if wrong else sum(c[1] for c in children),N
    for _ in range(5000):
        q=rng.choice([2,3,4,5]);ds=[rng.randrange(1,q) for _ in range(rng.randrange(1,5))];b=bool(rng.randrange(2));R,D,N=sample(q,ds,b);K=prod(q-d for d in ds)
        assert 0<=R<=N and 0<=D<=N
        if b:
            assert R*N>=K*D
            sharp=min((q-(0 if q in (2,4) and d==1 else d))*prod(q-x for x in ds[i+1:])*q**i for i,d in enumerate(ds))
            assert R*N>=sharp*D
        else:assert R>=K
        trees+=1
    out=dict(polynomial_checks=coeffs,root_count_cases=rows,bellman_cases=cases,adaptive_trees=trees,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
