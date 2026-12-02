from itertools import product
from pathlib import Path
from fractions import Fraction
import json

def main():
    matrices=counts=union=cover=0
    for a in range(1,4):
        for p in range(1,5):
            for rows in product(range(1<<p),repeat=a):
                matrices+=1
                misses=[p-r.bit_count() for r in rows]
                for n in range(5):
                    trials=list(product(range(p),repeat=n))
                    miss_counts=[0]*a;bad=0;found=False
                    for seq in trials:
                        bits=sum(1<<i for i in set(seq))
                        fail=[not(bits&r) for r in rows]
                        for j,f in enumerate(fail):miss_counts[j]+=int(f)
                        bad+=any(fail);found|=not any(fail)
                    assert miss_counts==[m**n for m in misses];counts+=a
                    assert bad<=sum(miss_counts);union+=1
                    if a*max(misses)**n<p**n:
                        assert found;cover+=1
    block_bound=0
    for B in range(21):
        p=Fraction(2,3)**B
        k=(p.denominator+p.numerator-1)//p.numerator
        # exact (1-p)^k <= 1/2 via 1/(1-p)^k >= 1+kp >= 2.
        # Avoid huge rational exponentiation at large B; check integer certificate.
        assert k*p>=1
        if B<=10:assert (1-p)**k<=Fraction(1,2)
        block_bound+=1
    result=dict(matrices=matrices,exact_miss_counts=counts,union_bound_checks=union,strict_cover_certificates=cover,block_budget_checks=block_bound,status='pass')
    print(json.dumps(result,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
