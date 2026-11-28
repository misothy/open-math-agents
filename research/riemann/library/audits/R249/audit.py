"""R249: exact coverage of minimum-cost stopping nodes and frontier gap.
Uses R248's verified-by-enumeration slope-merge implementation as one comparator;
independently enumerates stopping antichain minima on small trees.
"""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from random import Random
import json
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'R248' if (base/'R248').is_dir() else base/'riemann-r248'))
from hull_audit import build
from audit import random_table


def check(q,m,mu,enumerate_small=False):
    curve,score,dual=build(q,m,mu)
    reach=[()]
    for h in reach:
        if len(h)<m:reach.extend(h+(r,) for r,w in enumerate(mu[h]) if w)
    active=[h for h in reach if len(h)<m]
    K=min(score(h)[1] for h in active);c=q-1
    delta=1-Q(m,c)*K-score(())[0]
    assert delta>=0 and K<=Q(c,c+m-1)
    @lru_cache(None)
    def cover(h):
        if len(h)==m:return Q(0)
        if score(h)[1]==K:return Q(1)
        return sum(w*cover(h+(r,)) for r,w in enumerate(mu[h]) if w)
    mass=cover(());H=curve(())
    assert H[0]==(0,0) and H[-1][0]==1 and mass>0
    assert max(a for a,r in H if r==K*a)==mass
    assert (H[-1][1]==K)==(mass==1)
    C=score(())[1];e=max(mu[()][r]*score((r,))[0] for r in range(1,q))-K/c
    assert 0<=C-K<=c*e<=c*delta
    for a,r in H:
        assert 0<=r-K*a<=a*(C-K)<=a*c*delta
    # The full set of minimum deterministic cost pairs by an independent
    # recursive stop-or-continue enumeration (not slope merging).
    if enumerate_small:
        @lru_cache(None)
        def stop(h):
            if len(h)==m:return {Q(0):Q(0)}
            z={Q(0):Q(0)}
            for i,w in enumerate(mu[h]):
                if not w:continue
                nxt={}
                for a,b in z.items():
                    for x,y in stop(h+(i,)).items():
                        aa=a+w*x;bb=b+w*y
                        nxt[aa]=min(nxt.get(aa,bb),bb)
                z=nxt
            z[Q(1)]=min(z.get(Q(1),score(h)[1]),score(h)[1])
            return z
        z=stop(())
        assert max(a for a,r in z.items() if r==K*a)==mass
    if K==Q(c,c+m-1):assert C==K and mass==1 and H==[(0,0),(1,K)]
    return len(active),len(H),mass==1,K==Q(c,c+m-1),delta>0 and mass==1


def main():
    rng=Random(249);cases=nodes=vertices=small=linear=endpoint=blind=0
    def run(q,m,mu,enum=False):
        nonlocal cases,nodes,vertices,small,linear,endpoint,blind
        n,v,l,e,b=check(q,m,mu,enum)
        cases+=1;nodes+=n;vertices+=v;small+=enum;linear+=l;endpoint+=e;blind+=b
    ds=[(Q(a,2),Q(b,2),Q(2-a-b,2)) for a in range(3) for b in range(3-a)]
    for row in product(ds,repeat=4):run(3,2,dict(zip([(),(0,),(1,),(2,)],row)),True)
    for q in (3,5,7):
        for _ in range(80):
            m=rng.randrange(1,5);run(q,m,random_table(rng,q,m),m<=2)
    examples=[]
    for q in (3,5,7,11):
        c=q-1
        for m in (1,2,3,4):
            K=Q(c,c+m-1)
            mu={}
            for l in range(m):
                U=1-Q(m-l-1,c)*K
                for h in product(range(q),repeat=l):mu[h]=(1-K/U,)+(K/(c*U),)*c
            old=build(q,m,mu)[1](())[0]
            run(q,m,mu)
            # Same entire true-claim frontier, maximal change in soundness
            # by putting all initial probability on a single nonmidpoint.
            mu[()]=(Q(0),Q(1))+(Q(0),)*(c-1)
            run(q,m,mu)
            curve,score,_=build(q,m,mu)
            assert score(())[0]==0 and curve(())==[(0,0),(1,K)]
            examples.append(dict(q=q,m=m,K=str(K),canonical_false_acceptance=str(1-old),perturbed_false_acceptance='1'))
    res=dict(tree_cases=cases,reached_nodes=nodes,hull_vertices=vertices,antichain_enumeration_checks=small,linear_frontiers=linear,maximum_rigidity_cases=endpoint,positive_slack_linear_frontiers=blind,explicit_indistinguishable_pairs=examples)
    print(json.dumps(res,indent=2));Path(__file__).with_name('results.json').write_text(json.dumps(res,indent=2)+'\n')
if __name__=='__main__':main()
