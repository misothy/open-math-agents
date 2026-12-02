from itertools import combinations, product
from fractions import Fraction
from random import Random
from math import comb
import json
from pathlib import Path

def first(Q,W):
    return next((x for x in Q if all(v in W for v in x)),None)

def play(P,W,q):
    hist=[]
    for _ in range(q): hist.append(first(P(tuple(hist)),W))
    return tuple(hist)

def main():
    rng=Random(222); local=adaptive=budget=matrix=frontier=0
    for N in range(1,5):
        U=set(range(N)); tuples=[x for t in range(3) for x in product(range(N),repeat=t)]
        Ws=[set(x) for h in range(N+1) for x in combinations(range(N),h)]
        for Q in [(),*((x,) for x in tuples),*product(tuples,repeat=2)]:
            a=first(Q,U)
            for W in Ws:
                if a is None or all(x in W for x in a): assert first(Q,W)==a
                local+=1
        for _ in range(100):
            q=rng.randrange(0,7); t=rng.randrange(1,4); seed=rng.getrandbits(64)
            def P(hist):
                r=Random(repr((seed,hist)));return [tuple(r.randrange(N) for _ in range(r.randrange(t+1))) for _ in range(r.randrange(6))]
            a=play(P,U,q); S={x for y in a if y is not None for x in y}
            assert sum(len(y) for y in a if y is not None)<=q*t;budget+=1
            for W in Ws:
                if S<=W: assert play(P,W,q)==a
                adaptive+=1
    for C,M in [(1,1),(2,2),(3,3),(4,3)]:
        for full in product((0,1),repeat=C):
            for bits in product((0,1),repeat=C*M):
                rows=[sum(bits[c*M:(c+1)*M]) for c in range(C)];cols=[sum(bits[d::M]) for d in range(M)]
                R=min((rows[c] for c in range(C) if full[c]),default=M)
                K=min(sum(full),C-max(cols))
                assert (M+R)*K<=M*C;matrix+=1
    for N in range(1,41):
        for h in range(1,N+1):
            M=comb(N,h)
            for L in range(N+1):
                R=comb(N-L,h);p=Fraction(M,M+R)
                assert p==1-p*Fraction(R,M)
                if h==1: assert (p>=Fraction(2,3))==(2*L>=N)
                frontier+=1
    result=dict(local_priority_checks=local,adaptive_transcript_checks=adaptive,exposure_budget_checks=budget,finite_minimax_matrices=matrix,exact_frontier_checks=frontier)
    result['total']=sum(result.values());result['status']='pass';print(json.dumps(result,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
