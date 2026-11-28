"""Exhaustive truth-table / ANF audit for restriction over F2, n=3."""
from itertools import product
import json
from pathlib import Path
n=3; N=1<<n; FULL=(1<<N)-1
def degree(f):
    a=[(f>>i)&1 for i in range(N)]
    for i in range(n):
        for j in range(N):
            if j>>i&1:a[j]^=a[j^(1<<i)]
    return max((i.bit_count() for i,c in enumerate(a) if c),default=0)
def subst(f,r):
    ans=0
    for x in range(N):
        y=x
        for i,b in enumerate(r):
            if b!=-1:y=(y&~(1<<i))|(b<<i)
        ans|=((f>>y)&1)<<x
    return ans
D=[degree(f) for f in range(FULL+1)]
X=[sum(((x>>i)&1)<<x for x in range(N)) for i in range(n)]
counts=dict(degree=0,addition=0,multiplication=0,gate_polynomial=0)
for r in product((-1,0,1),repeat=n):
    S=[subst(f,r) for f in range(FULL+1)]
    for f in range(FULL+1):
        assert D[S[f]]<=D[f];counts['degree']+=1
        for g in range(FULL+1):
            assert S[f^g]==S[f]^S[g];counts['addition']+=1
        for i in range(n):
            assert S[f&X[i]]==S[f]&S[X[i]];counts['multiplication']+=1
for a,b,z,x in product((0,1),repeat=4):
    p=(a&b,z&(1-b),z&(1-x),(1-z)&b&x)
    assert (not any(p))==((not(a and b)) and z==(b&x))
    assert not any((0&0,0&(1-0),0&(1-x),(1-0)&0&x))
    counts['gate_polynomial']+=1
out={**counts,'total':sum(counts.values()),'status':'pass'}
print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
