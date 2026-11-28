"""Independent exact affine-message optimization audit, incl odd extension fields."""
from itertools import product
from random import Random
from pathlib import Path
import json

def ops(p, nonsquare=None):
    if nonsquare is None:
        return p, lambda a,b:(a+b)%p, lambda a,b:a*b%p
    def add(a,b):
        x,y=divmod(a,p);u,v=divmod(b,p)
        return ((x+u)%p)*p+(y+v)%p
    def mul(a,b):
        x,y=divmod(a,p);u,v=divmod(b,p)
        return ((x*v+y*u)%p)*p+(y*v+nonsquare*x*u)%p
    return p*p,add,mul

def main():
    rng=Random(237);vectors=errors=optima=true_cases=0;by_field={}
    for p,ns in [(3,None),(5,None),(7,None),(3,2),(5,2)]:
        q,add,mul=ops(p,ns)
        for a in range(1,q):assert len({mul(a,x) for x in range(q)})==q
        roots={(a,b):tuple(x for x in range(q) if add(a,mul(b,x))==0) for a,b in product(range(q),repeat=2)}
        if q==3: ws=product(range(5),repeat=q)
        elif q==5:ws=product(range(3),repeat=q)
        else:ws=(tuple(rng.randrange(11) for _ in range(q)) for _ in range(250))
        v0,e0,o0,t0=vectors,errors,optima,true_cases
        for w in ws:
            vectors+=1
            total=sum(w);expected=total-max(w[1:]);true_expected=sum(w[1:])
            for a in range(1,q):
                costs=[]
                for b in range(q):
                    rs=roots[a,b];assert len(rs)<=1 and 0 not in rs
                    cost=total-sum(w[x] for x in rs)
                    assert cost>=expected;costs.append(cost);errors+=1
                assert min(costs)==expected;optima+=1
            for b in range(1,q):
                assert roots[0,b]==(0,)
                assert total-sum(w[x] for x in roots[0,b])==true_expected;true_cases+=1
        by_field[str(q)]={'weight_vectors':vectors-v0,'false_message_checks':errors-e0,'false_optima':optima-o0,'true_deviation_checks':true_cases-t0}
    q,add,mul=ops(3); records=[(1,1),(1,1)]
    saved=sum(w for x,w in records if add(1,mul(2,x))==0)
    assert saved>max(w for _,w in records)
    out=dict(weight_vectors=vectors,false_message_checks=errors,false_optima=optima,true_deviation_checks=true_cases,by_field=by_field,duplicate_label_negative_control='pass',status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
