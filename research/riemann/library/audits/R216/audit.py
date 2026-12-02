"""Exhaustive local projection audit on three Boolean variables.
Checks clause sets, including tautologies; not a kernel proof.
"""
from itertools import product
import json
from pathlib import Path
n=3; U=(1<<(2*n))-1
checks=0; surviving=0; subchecks=0
for rho in product((-1,0,1),repeat=n):
    true=sum(1<<(2*i+b) for i,b in enumerate(rho) if b!=-1)
    free=sum(3<<(2*i) for i,b in enumerate(rho) if b==-1)
    for p in range(2*n):
        P=1<<p; Q=1<<(p^1)
        for c in range(U+1):
            if not c&P: continue
            for d in range(U+1):
                if not d&Q: continue
                e=(c&~P)|(d&~Q); checks+=1
                if e&true: continue
                surviving+=1
                rc=c&free; rd=d&free; re=e&free
                if not c&true and not rc&~re: continue
                if not d&true and not rd&~re: continue
                assert not(c&true or d&true) and free&P
                a=rc
                while True:
                    b=rd
                    while True:
                        if not a&P: out=a
                        elif not b&Q: out=b
                        else: out=(a&~P)|(b&~Q)
                        assert not out&~re
                        subchecks+=1
                        if b==0:break
                        b=(b-1)&rd
                    if a==0:break
                    a=(a-1)&rc
result={'local_resolution_restrictions':checks,'surviving_resolvents':surviving,'projected_parent_subclause_pairs':subchecks,'status':'pass'}
print(json.dumps(result,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
