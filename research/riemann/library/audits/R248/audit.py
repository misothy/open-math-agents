"""Independent exact checks: direct monomial evaluation, ordinary messages,
centered affine game translation and exact randomized deviation frontier."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from random import Random
import json
from pathlib import Path

def poly_value(coeff, x, q):
    z=0
    for mask,a in enumerate(coeff):
        term=a
        for i,v in enumerate(x):
            if mask>>i&1: term=term*v%q
        z+=term
    return z%q

def total(coeff,prefix,m,q):
    return sum(poly_value(coeff,prefix+s,q) for s in product((0,1),repeat=m-len(prefix)))%q

def honest(coeff,prefix,m,q):
    a=total(coeff,prefix+(0,),m,q)
    return a,(total(coeff,prefix+(1,),m,q)-a)%q

def direct_coeff(coeff,prefix,m,q):
    # Independently sum every monomial after the prefix: each missing
    # variable in a monomial contributes factor 1, each absent one 2.
    a=b=0; j=len(prefix)
    for mask,w in enumerate(coeff):
        for i,v in enumerate(prefix):
            if mask>>i&1:w=w*v%q
        for i in range(j+1,m):
            if not (mask>>i&1):w=2*w%q
        if mask>>j&1:b+=w
        else:a+=w
    return a%q,b%q

def random_table(rng,q,m):
    table={}
    for l in range(m):
        for h in product(range(q),repeat=l):
            v=[rng.randrange(4) for _ in range(q)]
            if not any(v):v[0]=1
            table[h]=tuple(Q(a,sum(v)) for a in v)
    return table

def compare(q,m,coeff,mu,claim,msg):
    inv2=pow(2,-1,q); count=0
    def actual(h,prefix,claim):
        nonlocal count
        count+=1
        if len(h)==m:return Q(claim!=poly_value(coeff,prefix,q)),Q(0)
        a,b=honest(coeff,prefix,m,q)
        assert (a,b)==direct_coeff(coeff,prefix,m,q)
        assert (2*a+b)%q==total(coeff,prefix,m,q)
        s=msg[h]
        if s is None or (2*s[0]+s[1])%q!=claim:return Q(1),Q(1)
        ra=de=Q(0)
        for r,w in enumerate(mu[h]):
            x=(r+inv2)%q
            assert total(coeff,prefix+(x,),m,q)==(a+b*x)%q
            ar,ad=actual(h+(r,),prefix+(x,),(s[0]+s[1]*x)%q)
            ra+=w*ar;de+=w*ad
        return ra,de if s==(a,b) else Q(1)
    def decode(h,prefix,claim):
        if len(h)==m:return ()
        s=msg[h]
        if s is None or (2*s[0]+s[1])%q!=claim:return None
        b=(s[1]-direct_coeff(coeff,prefix,m,q)[1])%q
        return b,tuple(decode(h+(r,),prefix+((r+inv2)%q,),
                              (s[0]+s[1]*(r+inv2))%q) for r in range(q))
    def game(h,delta,plan):
        if len(h)==m:return Q(delta!=0),Q(0)
        if plan is None:return Q(1),Q(1)
        b,children=plan;ra=de=Q(0)
        for r,w in enumerate(mu[h]):
            ar,ad=game(h+(r,),(delta*inv2+b*r)%q,children[r]);ra+=w*ar;de+=w*ad
        return ra,de if delta==0 and b==0 else Q(1)
    assert actual((),(),claim)==game((),(claim-total(coeff,(),m,q))%q,decode((),(),claim))
    return count,decode((),(),claim)

def encode(q,m,coeff,claim,plan):
    inv2=pow(2,-1,q);msg={}
    def go(h,prefix,claim,plan):
        if len(h)==m:return
        if plan is None:msg[h]=None;return
        b,children=plan;A,B=direct_coeff(coeff,prefix,m,q)
        a=(A+(claim-total(coeff,prefix,m,q)-b)*inv2)%q;v=(B+b)%q
        assert (2*a+v)%q==claim
        msg[h]=(a,v)
        for r in range(q):
            x=(r+inv2)%q;go(h+(r,),prefix+(x,),(a+v*x)%q,children[r])
    go((),(),claim,plan);return msg

def random_plan(rng,q,m):
    if m==0:return ()
    if rng.randrange(7)==0:return None
    return rng.randrange(q),tuple(random_plan(rng,q,m-1) for _ in range(q))

def frontier(q,m,coeff,mu):
    """Independent enumeration of minimum risk for each deterministic
    deviation mass using actual endpoint-consistent coefficient messages."""
    inv2=pow(2,-1,q)
    def prefix(h):return tuple((r+inv2)%q for r in h)
    @lru_cache(None)
    def pairs(h,claim):
        if len(h)==m:return {Q(0):Q(claim!=poly_value(coeff,prefix(h),q))}
        a,b=honest(coeff,prefix(h),m,q);out={Q(1):Q(1)}
        for A,B in product(range(q),repeat=2):
            if (2*A+B)%q!=claim:continue
            child=[pairs(h+(r,),(A+B*(r+inv2))%q) for r in range(q)]
            if (A,B)!=(a,b):
                risk=sum(w*min(d.values()) for w,d in zip(mu[h],child));out[Q(1)]=min(out[Q(1)],risk)
            else:
                z={Q(0):Q(0)}
                for w,d in zip(mu[h],child):
                    t={}
                    for d0,v0 in z.items():
                        for d1,v1 in d.items():
                            x=d0+w*d1;y=v0+w*v1;t[x]=min(t.get(x,Q(1)),y)
                    z=t
                for x,y in z.items():out[x]=min(out.get(x,Q(1)),y)
        return out
    @lru_cache(None)
    def bell(h):
        if len(h)==m:return Q(1),Q(1)
        w=[mu[h][r]*bell(h+(r,))[0] for r in range(q)]
        return sum(w)-max(w[1:]),sum(w[1:])
    @lru_cache(None)
    def stop(h):
        if len(h)==m:return {Q(0):Q(0)}
        t={Q(0):Q(0)}
        for r,w in enumerate(mu[h]):
            u={}
            for x,y in t.items():
                for a,b in stop(h+(r,)).items():
                    v=x+w*a;u[v]=min(u.get(v,Q(1)),y+w*b)
            t=u
        t[Q(1)]=min(t.get(Q(1),Q(1)),bell(h)[1]);return t
    actual=pairs((),total(coeff,(),m,q));stopping=stop(())
    assert actual==stopping
    def hull(d):
        h=[]
        for p in sorted(d.items()):
            while len(h)>=2 and (h[-1][1]-h[-2][1])*(p[0]-h[-1][0]) >= (p[1]-h[-1][1])*(h[-1][0]-h[-2][0]):h.pop()
            h.append(p)
        return h
    h=hull(actual);slopes=[(b[1]-a[1])/(b[0]-a[0]) for a,b in zip(h,h[1:])]
    assert len(slopes)<=sum(q**l for l in range(m))
    checks=0
    for lam in set(slopes+[Q(i,12) for i in range(-2,17)]):
        def f(h):
            if len(h)==m:return Q(0)
            return min(bell(h)[1]-lam,sum(w*f(h+(r,)) for r,w in enumerate(mu[h])))
        assert f(())==min(v-lam*d for d,v in actual.items());checks+=1
    return len(actual),len(slopes),checks,h

def main():
    rng=Random(248);plans=states=roundtrip=local=0;frontiers=pairs=dual=segments=0;example=None
    for q in (3,5,7):
        for m in range(4):
            for _ in range(30):
                coeff=[rng.randrange(q) for _ in range(1<<m)];mu=random_table(rng,q,m);claim=rng.randrange(q)
                msg={h:(None if rng.randrange(7)==0 else (rng.randrange(q),rng.randrange(q))) for h in mu}
                n,_=compare(q,m,coeff,mu,claim,msg);states+=n;plans+=1
                plan=random_plan(rng,q,m);msg=encode(q,m,coeff,claim,plan)
                n,p=compare(q,m,coeff,mu,claim,msg);assert p==plan;states+=n;roundtrip+=1
                for l in range(m):
                    prefix=tuple(rng.randrange(q) for _ in range(l));a,b=honest(coeff,prefix,m,q)
                    assert (a,b)==direct_coeff(coeff,prefix,m,q)
                    for A,B,r in product(range(q),repeat=3):
                        c=(2*A+B)%q;x=(r+pow(2,-1,q))%q
                        assert ((A+B*x)-total(coeff,prefix+(x,),m,q))%q==((c-total(coeff,prefix,m,q))*pow(2,-1,q)+(B-b)*r)%q
                        local+=1
    ds=[(Q(a,2),Q(b,2),Q(2-a-b,2)) for a in range(3) for b in range(3-a)]
    for row in product(ds,repeat=4):
        mu=dict(zip([(),(0,),(1,),(2,)],row));coeff=[rng.randrange(3) for _ in range(4)]
        n,s,c,h=frontier(3,2,coeff,mu);frontiers+=1;pairs+=n;dual+=c;segments+=s
        if len(h)>2 and example is None:example={'tree':{str(k):[str(x) for x in v] for k,v in mu.items()},'hull':[[str(a),str(b)] for a,b in h]}
    for q in (3,5):
        for _ in range(30):
            m=3 if q==3 else 2;mu=random_table(rng,q,m);coeff=[rng.randrange(q) for _ in range(1<<m)]
            n,s,c,h=frontier(q,m,coeff,mu);frontiers+=1;pairs+=n;dual+=c;segments+=s
            if len(h)>2 and example is None:example={'tree':{str(k):[str(x) for x in v] for k,v in mu.items()},'hull':[[str(a),str(b)] for a,b in h]}
    result=dict(arbitrary_message_plans=plans,roundtrip_plans=roundtrip,visited_actual_states=states,local_transition_checks=local,frontier_cases=frontiers,distinct_deviation_masses_summed=pairs,dual_checks=dual,hull_segments_summed=segments,nonlinear_example=example)
    print(json.dumps(result,indent=2));Path(__file__).with_name('results.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
