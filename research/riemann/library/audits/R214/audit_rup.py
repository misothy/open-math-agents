"""Independent executable check of R213/RUP construction. Standard library only."""
from itertools import product
import json
from pathlib import Path

def construct(rows,m):
    s=len(rows); p=list(range(1,s+1)); a=list(range(s+1,2*s+1)); u=list(range(2*s+1,2*s+m+1)); v=list(range(2*s+m+1,2*s+2*m+1)); y=list(range(2*s+2*m+1,2*s+3*m+1)); t=[y[0]]+list(range(2*s+3*m+1,2*s+4*m)); F=[]
    for i,rs in enumerate(rows):
        F.extend([(p[i],a[i]),(p[i],-a[i])])
        for e in rs: F.extend([(-p[i],u[e]),(-p[i],v[e])])
    for e in range(m): F.extend([(-y[e],u[e]),(-y[e],v[e]),(y[e],-u[e],-v[e])])
    for e in range(1,m): F.extend([(-t[e],t[e-1]),(-t[e],y[e]),(t[e],-t[e-1],-y[e])])
    F.append((-t[-1],)); return F,p

def conflict(F,assumptions=()):
    K=set(assumptions)
    while True:
        if any(-l in K for l in K): return True
        new=set()
        for c in F:
            if any(l in K for l in c): continue
            avail=[l for l in c if -l not in K]
            if not avail: return True
            if len(avail)==1: new.add(avail[0])
        if new<=K: return False
        K|=new

def audit():
    counts=dict(instances=0,selection_checks=0,rup_checks=0,certificate_checks=0,unsat_promise_checks=0)
    for m in range(1,5):
        for s in range(1,4):
            for masks in product(range(1<<m),repeat=s):
                rows=[{e for e in range(m) if mask>>e&1} for mask in masks]
                F,p=construct(rows,m); counts['instances']+=1
                assert all(1<=len(c)<=3 for c in F)
                for i,pi in enumerate(p):
                    assert conflict(F,(-pi,)); counts['rup_checks']+=1
                    c,d=F[sum(2+2*len(r) for r in rows[:i]):][:2]
                    a=c[1]; assert a==-d[1] and (set(c)|set(d))-{a,-a}=={pi}; counts['certificate_checks']+=1
                for mask in range(1<<s):
                    chosen=[i for i in range(s) if mask>>i&1]
                    covered=set().union(*(rows[i] for i in chosen))
                    assert conflict(F,[p[i] for i in chosen]) == (len(covered)==m), (rows,chosen,F)
                    counts['selection_checks']+=1
                if len(set().union(*rows))==m:
                    assert conflict(F,p); counts['unsat_promise_checks']+=1
    counts['total_checks']=sum(v for k,v in counts.items() if k!='instances')
    return counts
if __name__=='__main__':
    out=audit(); print(json.dumps(out,indent=2)); Path(__file__).with_name('audit_rup_results.json').write_text(json.dumps(out,indent=2)+'\n')
