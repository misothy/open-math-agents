from itertools import product
from random import Random
import json
from pathlib import Path

def compile_terms(A,start):
    terms=[(start,())]
    for i,layer in A:
        allow=tuple(int(f[0]!=f[1]) for f in layer)
        flip=tuple(f[0] for f in layer)
        terms=[(s,rs+((i,allow,flip),)) for s,rs in terms]
        for b in (0,1):
            mask=tuple(int(v==b and layer[b][0]==layer[b][1]) for v in (0,1))
            terms.append((layer[b][0],((i,mask,(0,0)),)))
    return terms

def run(A,x,start):
    for i,layer in A:start=layer[x[i]][start]
    return start

def eval_term(T,x):
    s,rs=T
    for i,allow,flip in rs:
        if not allow[x[i]]:return None
        s^=flip[x[i]]
    return s

def main():
    r=Random(227); terms=paths=joint=slots=0
    for _ in range(260):
        n=r.randrange(0,8); d=r.randrange(1,6)
        order=list(range(n));r.shuffle(order)
        A=[(i,tuple(tuple(r.randrange(2) for _ in range(2)) for _ in range(2))) for i in order]
        r.shuffle(order)
        B=[(i,tuple(tuple(r.randrange(d) for _ in range(d)) for _ in range(2))) for i in order]
        a=r.randrange(2);b=r.randrange(d);accA={p for p in (0,1) if r.randrange(2)};accB={s for s in range(d) if r.randrange(2)}
        w=[tuple(r.randrange(-3,4) for _ in range(2)) for _ in range(n)]
        ref=0;ans=0
        for x in product((0,1),repeat=n):
            v=1
            for i,bit in enumerate(x):v*=w[i][bit]
            if run(A,x,a) in accA and run(B,x,b) in accB:ref+=v
        for base,rs in compile_terms(A,a):
            masks={i:(al,fl) for i,al,fl in rs}
            aligned=[(i,t,*masks.get(i,((1,1),(0,0)))) for i,t in B]
            table={(s,p):int(s in accB and p in accA) for s in range(d) for p in (0,1)}
            for i,t,al,fl in reversed(aligned):
                table={(s,p):sum(w[i][v]*table[t[v][s],p^fl[v]] for v in (0,1) if al[v]) for s in range(d) for p in (0,1)}
                slots+=4*d
            brute=0
            for x in product((0,1),repeat=n):
                s,p=b,base;v=1;valid=True
                for i,t,al,fl in aligned:
                    bit=x[i]
                    if not al[bit]:valid=False;break
                    v*=w[i][bit];s=t[bit][s];p^=fl[bit]
                orig=eval_term((base,rs),x)
                assert valid==(orig is not None)
                if valid:
                    assert p==orig and s==run(B,x,b)
                    if s in accB and p in accA:brute+=v
                paths+=1
            assert table[b,base]==brute;terms+=1;ans+=brute
        assert ans==ref;joint+=1
    out=dict(instances=joint,term_recurrence_checks=terms,aligned_assignment_checks=paths,scheduled_update_slots=slots,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
