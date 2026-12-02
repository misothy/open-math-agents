"""Direct slope-merge convex frontier algorithm; exact antichain LP hazards."""
from audit import frontier,random_table
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from random import Random
import json
from pathlib import Path

def hull(points):
    z={}
    for a,b in points:z[a]=min(z.get(a,b),b)
    out=[]
    for p in sorted(z.items()):
        while len(out)>=2 and (out[-1][1]-out[-2][1])*(p[0]-out[-1][0]) >= (p[1]-out[-1][1])*(out[-1][0]-out[-2][0]):out.pop()
        out.append(p)
    return out

def build(q,m,mu):
    @lru_cache(None)
    def score(h):
        if len(h)==m:return Q(1),Q(1)
        w=[mu[h][r]*score(h+(r,))[0] for r in range(q)]
        return sum(w)-max(w[1:]),sum(w[1:])
    @lru_cache(None)
    def curve(h):
        if len(h)==m:return [(Q(0),Q(0))]
        pieces=[]
        for r,w in enumerate(mu[h]):
            if not w:continue
            child=curve(h+(r,))
            for (a,b),(c,d) in zip(child,child[1:]):pieces.append(((d-b)/(c-a),w*(c-a)))
        pieces.sort();out=[(Q(0),Q(0))]
        for slope,width in pieces:
            a,b=out[-1];out.append((a+width,b+slope*width))
        out.append((Q(1),score(h)[1]))
        return hull(out)
    @lru_cache(None)
    def dual(h,lam):
        if len(h)==m:return Q(0)
        return min(score(h)[1]-lam,sum(w*dual(h+(r,),lam) for r,w in enumerate(mu[h])))
    return curve,score,dual

def hazard_test(q,m,mu,score,rng):
    # Construct a finite mixture of deterministic stopping policies.
    # Recover prefix-conditional first-stop masses, then realize them
    # independently by the conditional hazard construction.
    tables=[{h:bool(rng.randrange(3)==0) for h in mu} for _ in range(5)]
    weights=[Q(1,15),Q(2,15),Q(3,15),Q(4,15),Q(5,15)]
    theta={h:sum(w for w,t in zip(weights,tables) if t[h] and not any(t[h[:i]] for i in range(len(h)))) for h in mu}
    A=R=0;nodes=0
    def walk(h,p,survive):
        nonlocal A,R,nodes
        if len(h)==m:return
        ancestor=sum(theta[h[:i]] for i in range(len(h)))
        assert 0<=theta[h]<=1-ancestor and survive==1-ancestor
        hazard=theta[h]/survive if survive else Q(0)
        assert 0<=hazard<=1 and survive*hazard==theta[h]
        A+=p*survive*hazard;R+=p*survive*hazard*score(h)[1];nodes+=1
        for r,w in enumerate(mu[h]):
            if w:walk(h+(r,),p*w,survive*(1-hazard))
    walk((),Q(1),Q(1))
    def evaluate(t,h):
        if len(h)==m:return Q(0),Q(0)
        if t[h]:return Q(1),score(h)[1]
        x=y=Q(0)
        for r,w in enumerate(mu[h]):
            a,b=evaluate(t,h+(r,));x+=w*a;y+=w*b
        return x,y
    pairs=[evaluate(t,()) for t in tables]
    assert (A,R)==tuple(sum(w*p[j] for w,p in zip(weights,pairs)) for j in (0,1))
    return nodes

def main():
    rng=Random(2481);small=large=dualchecks=hazardcases=hazardnodes=segments=0;maximum=0
    ds=[(Q(a,2),Q(b,2),Q(2-a-b,2)) for a in range(3) for b in range(3-a)]
    for row in product(ds,repeat=4):
        mu=dict(zip([(),(0,),(1,),(2,)],row));curve,score,dual=build(3,2,mu)
        h=curve(());assert h==frontier(3,2,[rng.randrange(3) for _ in range(4)],mu)[3];small+=1
    for q in (3,5,7):
        for _ in range(40):
            m=rng.randrange(1,5);mu=random_table(rng,q,m);curve,score,dual=build(q,m,mu);h=curve(())
            if m<=2 or q==3 and m==3:
                assert h==frontier(q,m,[rng.randrange(q) for _ in range(1<<m)],mu)[3];small+=1
            else:large+=1
            assert h[0]==(0,0) and h[-1][0]==1
            reach=[()]
            for x in reach:
                if len(x)<m:reach.extend(x+(r,) for r,w in enumerate(mu[x]) if w)
            n=sum(len(x)<m for x in reach);assert len(h)-1<=n
            slopes=[(b[1]-a[1])/(b[0]-a[0]) for a,b in zip(h,h[1:])]
            for lam in set(slopes+[Q(i,16) for i in range(-2,19)]):
                assert min(b-lam*a for a,b in h)==dual((),lam);dualchecks+=1
            segments+=len(slopes);maximum=max(maximum,len(slopes));hazardnodes+=hazard_test(q,m,mu,score,rng);hazardcases+=1
    result=dict(actual_hull_comparisons=small,larger_tree_cases=large,dual_checks=dualchecks,randomized_hazard_cases=hazardcases,reached_hazard_nodes=hazardnodes,segments_summed=segments,max_segments=maximum)
    print(json.dumps(result,indent=2));Path(__file__).with_name('hull_results.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
