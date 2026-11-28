"""Finite exhaustive packing normal form audit, not a proof.
Each multiset of F samples is represented by combinations_with_replacement.
The optimal score is min(F,C - max_D misses(D))."""
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import json

def optimum(n,l,h,c):
    ds=[sum(1<<v for v in x) for x in combinations(range(n),h)]
    ss=[sum(1<<v for v in x) for x in combinations(range(n),l)]
    masks=[sum(1<<j for j,d in enumerate(ds) if not d&s) for s in ss]
    best=0; checked=0; bestfamily=None
    for f in range(c+1):
        for fam in combinations_with_replacement(range(len(ss)),f):
            misses=max((sum((masks[i]>>j)&1 for i in fam) for j in range(len(ds))),default=0)
            score=min(f,c-misses);checked+=1
            if score>best:best=score;bestfamily=fam
    return best,checked,bestfamily

def main():
    params=families=gaps=0;examples=[];single_checks=0
    for n in range(1,7):
        for l in range(n+1):
            for h in range(1,n+1):
                for c in (1,2,3,4):
                    k,checks,_=optimum(n,l,h,c);families+=checks;params+=1
                    M,R=comb(n,h),comb(n-l,h)
                    upper=M*c//(M+R)
                    assert k<=upper
                    if l:
                        obstruction=max(c//2,c-(n-h)//l)
                        assert k<=obstruction
                    if h==1:assert k==n*c//(2*n-l)
                    if l==1:
                        expected=max(f for f in range(c+1) if 2*f<=c+h*(f//n)+max(0,h-(n-f%n)))
                        assert k==expected;single_checks+=1
                    if k<upper:
                        gaps+=1
                        if len(examples)<12:examples.append(dict(n=n,l=l,h=h,c=c,upper=upper,optimum=k))
    k,checks,_=optimum(8,2,4,4);families+=checks;params+=1
    assert k==2 and comb(8,4)*4//(comb(8,4)+comb(6,4))==3
    gaps+=1
    inf=0
    for n in range(8,401,4):
        l=n//4;h=n//2;M,R=comb(n,h),comb(n-l,h)
        assert 4*M//(M+R)==3 and n-2*l>=h
        inf+=1
    out=dict(parameter_cases=params,enumerated_multisets=families,strict_integrality_gaps=gaps,single_sample_formula_checks=single_checks,infinite_family_parameter_checks=inf,examples=examples,explicit_power_of_two_gap=dict(n=8,l=2,h=4,c=4,upper=3,optimum=2),status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
