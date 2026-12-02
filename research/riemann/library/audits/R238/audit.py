from fractions import Fraction as F
from itertools import product
from random import Random
import json
from pathlib import Path

def bell(t):
    if t is None:return F(1),None
    p,ch=t;v=[bell(c) for c in ch];w=[a*b for a,(b,_) in zip(p,v)]
    return sum(w)-max(w[1:]), min([sum(w[1:])]+[k for a,(_,k) in zip(p,v) if a and k is not None])

def check_equal(t,q,m,K):
    B,_=bell(t);c=q-1
    assert c*(1-B)==m*K
    if not m:return 0
    p,ch=t;U=1-F(m-1,c)*K
    w=[a*bell(v)[0] for a,v in zip(p,ch)]
    assert sum(w[1:])==K and all(c*x==K for x in w[1:])
    assert p==(1-K/U,)+(K/(c*U),)*c
    return 1+sum(check_equal(v,q,m-1,K) for a,v in zip(p,ch) if a)

def compositions(n,q):
    if q==1:yield (n,);return
    for a in range(n+1):
        for b in compositions(n-a,q-1):yield (a,)+b

def main():
    exhaustive=equal=zero_equal=nodes=0
    for d,e in ((3,3),(4,4),(3,4),(4,3)):
        p=[tuple(F(a,d) for a in v) for v in compositions(d,3)]
        leaves=[(tuple(F(a,e) for a in v),(None,)*3) for v in compositions(e,3)]
        for a in p:
            for ch in product(leaves,repeat=3):
                t=(a,ch);B,K=bell(t);assert 2*(1-B)>=2*K;exhaustive+=1
                if 1-B==K:
                    equal+=1;zero_equal+=K==0;nodes+=check_equal(t,3,2,K)
    rng=Random(238)
    def randomtree(q,m):
        if m==0:return None
        w=[rng.randrange(4) for _ in range(q)]
        if not any(w):w[0]=1
        return (tuple(F(a,sum(w)) for a in w),tuple(randomtree(q,m-1) for _ in w))
    def opt(q,m,K):
        if m==0:return None
        U=1-F(m-1,q-1)*K;p=(1-K/U,)+(K/((q-1)*U),)*(q-1)
        return p,tuple(opt(q,m-1,K) if a else randomtree(q,m-1) for a in p)
    attained=0
    for q in (3,5,7):
        for m in range(1,5):
            for i in range(11):
                K=F(i,10)*F(q-1,q+m-2);t=opt(q,m,K);assert bell(t)[1]==K
                nodes+=check_equal(t,q,m,K);attained+=1
    t=((F(1),F(0),F(0)),(((F(1),F(0),F(0)),(None,)*3),((F(0),F(1),F(0)),(None,)*3),None))
    assert bell(t)==(F(1),F(0)) and bell(t[1][1])[0]==0
    out=dict(exhaustive_trees=exhaustive,equality_cases=equal,zero_rigidity_equalities=zero_equal,attaining_schedules=attained,reachable_nodes_checked=nodes,zero_weight_negative_control='pass',status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
