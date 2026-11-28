from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

def comps(n,k):
    if k==1:
        yield (n,); return
    for a in range(n+1):
        for b in comps(n-a,k-1): yield (a,)+b

local=0; schedules=0; attained=0
for q in (3,5,7,11):
    mid=pow(2,-1,q)
    for D in (2,3,4):
        for w in comps(D,q):
            c=F(D-w[mid],D); b=1-F(max(w[i] for i in range(q) if i!=mid),D)
            for delta in range(q):
                vals=[]
                for a in range(q):
                    slope=(delta-2*a)%q
                    if a==0 and slope==0: continue
                    vals.append(sum(w[x] for x in range(q) if (a+slope*x)%q==0))
                assert F(max(vals),D)==(1-c if delta==0 else 1-b)
                local+=1
for q in (3,5,7,11):
    D=4; mid=pow(2,-1,q)
    pairs=set()
    for w in comps(D,q):
        pairs.add((F(D-w[mid],D),1-F(max(w[i] for i in range(q) if i!=mid),D)))
    for m in range(1,5):
        for seq in product(pairs,repeat=m):
            B=F(1); K=F(1)
            for a,b in reversed(seq):
                K=min(K,a*B); B*=b
            assert 1-B>=F(m,q-1)*K
            assert K<=F(q-1,q+m-2)
            schedules+=1
for q in (3,5,7,11,101):
    for m in range(1,51):
        for j in range(21):
            K=F(q-1,q+m-2)*F(j,20); B=F(1); costs=[]
            for _ in range(m):
                a=K/B; b=1-a/F(q-1)
                assert 0<=a<=1
                costs.append(a*B); B*=b
            assert min(costs)==K and 1-B==F(m,q-1)*K
            attained+=1
out=dict(local_affine_checks=local,distinct_schedule_checks=schedules,frontier_attainment_checks=attained,total=local+schedules+attained)
print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
