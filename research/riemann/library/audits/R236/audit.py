from fractions import Fraction as F
from itertools import product
from random import Random
import json
from pathlib import Path

def compositions(n,q):
    if q==1:
        yield (n,);return
    for a in range(n+1):
        for b in compositions(n-a,q-1):yield (a,)+b

# Tree = (probabilities, children). None is terminal. First coordinate is midpoint.
def bell(t):
    if t is None:return F(1),None
    p,children=t
    vals=[bell(ch) for ch in children]
    w=[a*b for a,(b,_) in zip(p,vals)]
    C=sum(w[1:]);B=sum(w)-max(w[1:]);K=min([C]+[k for a,(_,k) in zip(p,vals) if a and k is not None])
    return B,K

def check(t,q,m):
    B,K=bell(t);c=q-1
    assert c*(1-B)>=m*K and (c+m-1)*K<=c
    return B,K

def actual(t,q,delta):
    # Independent exhaustive enumeration of legal affine errors, with
    # fields prime, coordinate 0 representing midpoint and others arbitrary.
    if t is None:return F(int(delta!=0))
    if delta==0:return F(0)
    p,children=t;u=pow(2,-1,q);rs=[u]+[r for r in range(q) if r!=u]
    return min(sum(w*actual(ch,q,(a+b*r)%q) for w,ch,r in zip(p,children,rs)) for a in range(q) for b in range(q) if (2*a+b)%q==delta)

def true_deviation(t,q):
    p,children=t;u=pow(2,-1,q);rs=[u]+[r for r in range(q) if r!=u]
    return min(sum(w*actual(ch,q,(a+b*r)%q) for w,ch,r in zip(p,children,rs)) for a in range(q) for b in range(q) if (a or b) and (2*a+b)%q==0)

def optimum(q,m,K):
    if m==0:return None
    a=K/(1-F(m-1,q-1)*K)
    t=optimum(q,m-1,K)
    return ((1-a,)+ (a/(q-1),)*(q-1),(t,)*q)

def main():
    rng=Random(236);exhaustive=0;random=0;field=0;attain=0;equal=0
    for root_den, child_den in ((3,3),(4,4),(3,4),(4,3)):
        ps=[tuple(F(a,root_den) for a in v) for v in compositions(root_den,3)]
        leaves=[(tuple(F(a,child_den) for a in v),(None,)*3) for v in compositions(child_den,3)]
        for p in ps:
            for children in product(leaves,repeat=3):
                B,K=check((p,children),3,2);exhaustive+=1
                if K>0 and 2*(1-B)==2*K:
                    equal+=1
                    a=K/(1-K/2)
                    assert p==(1-a,a/2,a/2)
                    for w,ch in zip(p,children):
                        if w:assert ch[0]==(1-K,K/2,K/2)
    def sample(q,m):
        if m==0:return None
        w=[rng.randrange(5) for _ in range(q)]
        if not any(w):w[0]=1
        return (tuple(F(a,sum(w)) for a in w),tuple(sample(q,m-1) for _ in w))
    for _ in range(500):
        q=rng.choice((3,5,7));m=rng.randrange(1,5);check(sample(q,m),q,m);random+=1
    for _ in range(100):
        q=rng.choice((3,5));m=rng.randrange(1,3);t=sample(q,m);B,K=check(t,q,m)
        for delta in range(1,q):assert actual(t,q,delta)==B;field+=1
        p,ch=t;assert true_deviation(t,q)==sum(w*bell(c)[0] for w,c in zip(p[1:],ch[1:]));field+=1
    for q in (3,5,7,11):
        for m in range(1,6):
            for i in range(11):
                K=F(i,10)*F(q-1,q+m-2);B,K2=check(optimum(q,m,K),q,m)
                assert K2==K and 1-B==F(m,q-1)*K;attain+=1
    out=dict(exhaustive_depth_two_trees=exhaustive,random_adaptive_trees=random,affine_strategy_comparisons=field,attainment_checks=attain,positive_equality_cases=equal,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
