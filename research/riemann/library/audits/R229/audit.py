from itertools import product
from random import Random
import json
from pathlib import Path

def main():
    rects=list(product(range(4),repeat=2))
    families=cells=unique=nonunique=fooling=0
    for fam in product(rects,repeat=3):
        M=[[sum(bool(a>>i&1 and b>>j&1) for a,b in fam) for j in range(2)] for i in range(2)]
        families+=1;cells+=4
        if max(map(max,M))<=1:unique+=1
        else:nonunique+=1
        for i,j in [(0,1),(1,0)]:
            if M[0][i] and M[1][j] and not(M[0][j] and M[1][i]):
                x={s for s,(a,b) in enumerate(fam) if a&1 and b>>i&1}
                y={s for s,(a,b) in enumerate(fam) if a&2 and b>>j&1}
                assert x and y and x.isdisjoint(y);fooling+=1
    rng=Random(229); comparisons=0;overlap=0
    for _ in range(1000):
        A,B,S,L,R=[rng.randrange(1,5) for _ in range(5)]
        left={(a,s,l):rng.randrange(2) for a,s,l in product(range(A),range(S),range(L))}
        right={(b,s,r):rng.randrange(2) for b,s,r in product(range(B),range(S),range(R))}
        for a,b in product(range(A),range(B)):
            count=sum(left[a,s,l]*right[b,s,r] for s,l,r in product(range(S),range(L),range(R)))
            terms=[sum(left[a,s,l] for l in range(L))*sum(right[b,s,r] for r in range(R)) for s in range(S)]
            assert count==sum(terms)
            assert bool(count)==any(terms)
            if count<=1:assert count==sum(bool(t) for t in terms)
            if count>1:overlap+=1
            comparisons+=1
    out=dict(rectangle_families=families,rectangle_cells=cells,disjoint_families=unique,overlapping_families=nonunique,fooling_pair_checks=fooling,split_witness_comparisons=comparisons,multiple_witness_cases=overlap,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
