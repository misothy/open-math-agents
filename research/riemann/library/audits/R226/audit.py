"""Independent exact finite audit of the original R68 construction."""
from itertools import product
from random import Random
import json
from pathlib import Path

# states 0/1 = live, 2 = absorbing dead

def compile_pair(n, clauses):
    a=[(i, ((0,1,2),(0,1,2))) for i in range(n)]
    groups=[[] for _ in range(n)]
    occ=n
    for c in clauses:
        assert c
        for j,(i,sign) in enumerate(c):
            end=j==len(c)-1
            trans=[]
            for v in (0,1):
                row=[]
                for s in (0,1,2):
                    if s==2: row.append(2)
                    else:
                        hit=bool(s or v==sign)
                        row.append((0 if hit else 2) if end else int(hit))
                trans.append(tuple(row))
            a.append((occ,tuple(trans)));groups[i].append(occ);occ+=1
    b=[]
    for i,grp in enumerate(groups):
        b.append((i,((0,0,2),(1,1,2))))
        b.extend((o,((0,2,2),(2,1,2))) for o in grp)
    assert sorted(i for i,_ in a)==sorted(i for i,_ in b)==list(range(occ))
    return a,b,occ

def run(diag,x):
    s=0
    for i,t in diag:s=t[x[i]][s]
    return s

def verify(n,clauses,rng):
    a,b,m=compile_pair(n,clauses)
    weights=[(rng.randrange(-3,4),rng.randrange(-3,4)) for i in range(n)]
    counts={x:0 for x in product((0,1),repeat=n)}
    bcount=counts.copy();joint=0;checks=0
    expected=sum(all(any(x[i]==s for i,s in c) for c in clauses) for x in counts)
    owners=[i for c in clauses for i,s in c]
    signs=[s for c in clauses for i,s in c]
    for x in product((0,1),repeat=m):
        aa=run(a,x)==0;bb=run(b,x)!=2
        same=all(x[n+j]==x[i] for j,i in enumerate(owners))
        clause_ok=True;off=n
        for c in clauses:
            clause_ok &= any(x[off+j]==s for j,(_,s) in enumerate(c));off+=len(c)
        assert aa==clause_ok and bb==same
        bcount[x[:n]]+=int(bb);counts[x[:n]]+=int(aa and bb)
        if aa and bb:
            w=1
            for i,v in enumerate(x[:n]):w*=weights[i][v]
            joint+=w
        checks+=1
    ref=0
    for x,k in counts.items():
        sat=all(any(x[i]==s for i,s in c) for c in clauses)
        assert bcount[x]==1 and k==int(sat)
        if sat:
            w=1
            for i,v in enumerate(x):w*=weights[i][v]
            ref+=w
    assert sum(counts.values())==expected and joint==ref
    assert joint%2==ref%2 and joint%7==ref%7
    return checks,len(counts)

def main():
    rng=Random(226);instances=assignments=fibers=0
    for n in (1,2):
        lits=list(product(range(n),(0,1)))
        cs=[c for k in (1,2) for c in product(lits,repeat=k)]
        for k in (0,1,2):
            for F in product(cs,repeat=k):
                a,b=verify(n,F,rng);instances+=1;assignments+=a;fibers+=b
    for _ in range(250):
        n=rng.randrange(1,6)
        F=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(4))]
        a,b=verify(n,F,rng);instances+=1;assignments+=a;fibers+=b
    out={'instances':instances,'expanded_assignment_checks':assignments,'original_fiber_checks':fibers,'weighted_checks':3*instances,'status':'pass'}
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
