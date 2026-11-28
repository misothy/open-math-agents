from itertools import combinations, combinations_with_replacement
from math import comb
import json
from pathlib import Path

def optimum(n,l,h,c):
    ds=[sum(1<<v for v in x) for x in combinations(range(n),h)]
    ss=[sum(1<<v for v in x) for x in combinations(range(n),l)]
    masks=[sum(1<<j for j,d in enumerate(ds) if not d&s) for s in ss]
    best=0; checked=0
    for f in range(c+1):
        for fam in combinations_with_replacement(range(len(ss)),f):
            misses=max(sum((masks[i]>>j)&1 for i in fam) for j in range(len(ds)))
            best=max(best,min(f,c-misses)); checked+=1
    return best,checked

def johnson(n,s,h,lam):
    if s<h: return None
    a=lam
    for j in reversed(range(h)):
        a=(n-j)*a//(s-j)
    return a

def main():
    cases=families=exact=improved=separate=0
    for n in range(1,8):
        for l in range(1,n+1):
            for h in range(1,n+1):
                for c in range(1,5):
                    if comb(n,l)>25 and c==4:continue
                    k,z=optimum(n,l,h,c);families+=z;cases+=1
                    ub=max(c//2,c-(n-h)//l)
                    assert k<=ub
                    if ub*l<=n:
                        assert k==ub;exact+=1
                    if k>c//2:
                        assert (c-k+1)*l>n-h
                    M,R=comb(n,h),comb(n-l,h)
                    avg=M*c//(M+R)
                    jb=max(i for i in range(c+1) if n-l<h or johnson(n,n-l,h,c-i)>=i)
                    assert k<=jb<=avg
                    if jb<avg: improved+=1
                    if k<min(jb,ub):separate+=1
    from random import Random
    r=Random(224); sched=0
    for _ in range(1000):
        n=r.randrange(1,11);q=r.randrange(0,7);t=r.randrange(0,6)
        S=[r.randrange(n) for _ in range(r.randrange(q*t+1))]
        chunks=[S[i*t:(i+1)*t] for i in range(q)]
        assert len(chunks)==q and sum(chunks,[])==S and all(len(g)<=t for g in chunks)
        for D in (set(),{r.randrange(n)},set(r.sample(range(n),r.randrange(n+1)))):
            transcript=[g if all(x not in D for x in g) else None for g in chunks]
            assert all(a is not None for a in transcript)==set(S).isdisjoint(D);sched+=1
    out=dict(parameter_cases=cases,enumerated_multisets=families,exact_disjoint_regime=exact,johnson_improvements=improved,gaps_after_both_bounds=separate,schedule_checks=sched,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
