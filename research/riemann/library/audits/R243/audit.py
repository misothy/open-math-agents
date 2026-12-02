"""Independent exact affine sum-check audit. Standard library only.
Enumerate actual uncentered legal messages and actual multilinear sums.
"""
from itertools import product
from functools import lru_cache
from fractions import Fraction as Q
from math import prod
import random

def distributions(q,d):
    if q==1: yield (d,)
    else:
        for a in range(d+1):
            for tail in distributions(q-1,d-a):yield (a,)+tail

def build_truth(q,m,coeff):
    @lru_cache(None)
    def poly(x):return sum(c*prod(x[i] for i in range(m) if mask>>i&1) for mask,c in enumerate(coeff))%q
    @lru_cache(None)
    def truth(h):return sum(poly(h+z) for z in product((0,1),repeat=m-len(h)))%q
    return truth

def actual_game(q,m,mu,truth):
    legal={c:tuple((a,b) for a,b in product(range(q),repeat=2) if (2*a+b)%q==c) for c in range(q)}
    @lru_cache(None)
    def reject(h,c):
        if len(h)==m:return Q(c!=truth(h))
        w=mu(h)
        return min([Q(1)]+[sum(w[r]*reject(h+(r,),(a+b*r)%q) for r in range(q) if w[r]) for a,b in legal[c]])
    @lru_cache(None)
    def pairs(h,c):
        if len(h)==m:return frozenset({(Q(c!=truth(h)),Q(0))})
        out={(Q(1),Q(1))};w=mu(h);H0,H1=truth(h+(0,)),truth(h+(1,))
        for a,b in legal[c]:
            dev=(a!=H0 or (a+b)%q!=H1)
            kids=[pairs(h+(r,),(a+b*r)%q) if w[r] else {(Q(0),Q(0))} for r in range(q)]
            for child in product(*kids):
                out.add((sum(w[r]*child[r][0] for r in range(q)),Q(1) if dev else sum(w[r]*child[r][1] for r in range(q))))
        return frozenset(out)
    return reject,pairs

def bellman(q,m,mu):
    u=pow(2,-1,q)
    @lru_cache(None)
    def calc(h):
        if len(h)==m:return Q(1),Q(1)
        kids=[calc(h+(r,)) for r in range(q)];w=mu(h);cs=[w[r]*kids[r][0] for r in range(q)]
        C=sum(cs[r] for r in range(q) if r!=u);B=sum(cs)-max(cs[r] for r in range(q) if r!=u)
        return B,min([C]+[kids[r][1] for r in range(q) if w[r]])
    return calc

def check(q,m,mu,truth,all_pairs=False):
    reject,pairs=actual_game(q,m,mu,truth);calc=bellman(q,m,mu);B,K=calc(());states=0
    for l in range(m+1):
        for h in product(range(q),repeat=l):
            b,_=calc(h)
            for c in range(q):
                assert reject(h,c)==(0 if c==truth(h) else b)
                states+=1
    assert 1-B>=Q(m,q-1)*K and K<=Q(q-1,q+m-2)
    outcomes=0
    if all_pairs:
        vals=pairs((),truth(()));outcomes=len(vals)
        assert min(r/d for r,d in vals if d)==K
        assert all(r>=K*d for r,d in vals)
    return states,outcomes

def main():
    rng=random.Random(243);trees=states=outcomes=equality=0
    q=3;m=2;ds=tuple(distributions(q,2));truth=build_truth(q,m,(2,1,2,1))
    for row in product(ds,repeat=4):
        table={():tuple(Q(x,2) for x in row[0])};table.update({(i,):tuple(Q(x,2) for x in row[i+1]) for i in range(q)})
        mu=table.__getitem__;a,b=check(q,m,mu,truth,True);states+=a;outcomes+=b;trees+=1
        B,K=bellman(q,m,mu)(());equality+=(1-B==Q(m,q-1)*K)
    print('exhaustive trees, state-claim comparisons, distinct outcome pairs, frontier equalities:',trees,states,outcomes,equality,flush=True)
    random_trees=random_states=0
    for q in (3,5,7):
        for _ in range(12):
            m=rng.randrange(1,4);table={}
            for l in range(m):
                for h in product(range(q),repeat=l):
                    raw=[rng.randrange(5) for _ in range(q)]
                    if not any(raw):raw[0]=1
                    table[h]=tuple(Q(x,sum(raw)) for x in raw)
            truth=build_truth(q,m,tuple(rng.randrange(q) for _ in range(1<<m)))
            a,_=check(q,m,table.__getitem__,truth);random_states+=a;random_trees+=1
    print('random actual polynomial trees, state-claim comparisons:',random_trees,random_states,flush=True)
    schedules=schedule_states=0
    for q in (3,5,7):
        for m in range(1,4):
            for j in range(5):
                K=Q(j,4)*Q(q-1,q+m-2);u=pow(2,-1,q)
                def mu(h):
                    l=m-len(h);U=1-Q(l-1,q-1)*K
                    return tuple(1-K/U if r==u else K/((q-1)*U) for r in range(q))
                B,R=bellman(q,m,mu)(());assert R==K and 1-B==Q(m,q-1)*K
                truth=build_truth(q,m,tuple(rng.randrange(q) for _ in range(1<<m)))
                a,_=check(q,m,mu,truth,m<=2 and q==3);schedule_states+=a;schedules+=1
    print('attaining schedules, state-claim comparisons:',schedules,schedule_states,flush=True)
    for q in (3,5,7):
        u=pow(2,-1,q)
        for a,b in product(range(q),repeat=2):
            delta=(2*a+b)%q
            if delta:assert (a+b*u)%q!=0
            elif b:assert a!=0
    print('claim-dependent negative control passed')

if __name__=='__main__':main()
