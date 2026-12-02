"""R200: exact suffix collapse over prime fields, including non-Boolean prefixes."""
from itertools import product, permutations
from random import Random
import json
from pathlib import Path

def label_bits(j,ell): return tuple((j>>k)&1 for k in range(ell))
def lit(t,v,q): return v if t else (1-v)%q
def poly(X,Y,q):
    n=len(X);ell=(n-1).bit_length();rows=[Y[i*ell:(i+1)*ell] for i in range(n)]
    z=1
    for i in range(n):
        for j in range(i):
            eq=1
            for u,v in zip(rows[i],rows[j]):eq=eq*(1-u-v+2*u*v)%q
            z=z*(1-eq)%q
    for i,row in enumerate(rows):
        val=0
        for j in range(n):
            t=X[i][j]
            for b,v in zip(label_bits(j,ell),row):t=t*lit(b,v,q)%q
            val=(val+t)%q
        z=z*val%q
    return z

def main():
    rng=Random(235); cases=terms=identities=0
    for n in (2,3,4):
        ell=(n-1).bit_length();m=n*ell
        for q in (2,3,5,7):
            for _ in range(25):
                X=[[rng.randrange(q) for _ in range(n)] for _ in range(n)]
                a=sum(poly(X,Y,q) for Y in product((0,1),repeat=m))%q
                b=sum(__import__('math').prod(X[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))%q
                assert a==b;identities+=1
            for _ in range(50):
                chosen=[rng.randrange(-1,n) for _ in range(n)]
                X=[[int(j==s) for j in range(n)] for s in chosen]
                target=tuple(b for j in chosen for b in label_bits(max(0,j),ell))
                for k in range(m+1):
                    prefix=tuple(rng.randrange(q) for _ in range(k))
                    total=0
                    for suffix in product((0,1),repeat=m-k):
                        v=poly(X,prefix+suffix,q);terms+=1
                        if -1 in chosen or suffix!=target[k:]:assert v==0
                        total=(total+v)%q
                    expected=0 if -1 in chosen else poly(X,prefix+target[k:],q)
                    assert total==expected;cases+=1
    result=dict(permanent_evaluation_checks=identities,residual_sum_checks=cases,suffix_terms_checked=terms,status='pass')
    print(json.dumps(result,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
