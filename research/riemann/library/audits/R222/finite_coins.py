"""Exact bounded-randomness single-deletion strategy; finite checks."""
from pathlib import Path
import json
from itertools import combinations, product

def main():
    constructions=0; positions=0; exhaustive=0
    for N in range(1,41):
        for L in range(N+1):
            for C in (1,2,3,4,5,7,8,16,31,32,64,127):
                K=N*C//(2*N-L)
                hits=[0]*N
                for i in range(K):
                    for j in range(L):hits[(i*L+j)%N]+=1
                assert min(hits)==K*L//N
                assert max(hits)-min(hits)<=1
                assert min(K,C-K+min(hits))==K
                assert (2*N-L)*K<=N*C<(2*N-L)*(K+1)
                constructions+=1;positions+=N
    for N in range(1,5):
        for L in range(N+1):
            sets=list(combinations(range(N),L))
            for C in range(1,5):
                best=0
                for F in range(C+1):
                    for family in product(sets,repeat=F):
                        coverage=min(sum(v in s for s in family) for v in range(N))
                        best=max(best,min(F,C-F+coverage))
                        exhaustive+=1
                assert best==N*C//(2*N-L)
    out=dict(constructive_parameter_checks=constructions,position_counts_checked=positions,exhaustive_coverage_families=exhaustive,total=constructions+positions+exhaustive,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('finite_coins_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
