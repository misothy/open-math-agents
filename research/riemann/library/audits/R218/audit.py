"""Exhaustive CNF/fiber linkage and solution enumeration (n=0..3)."""
from itertools import product
import json
from pathlib import Path
def run():
    ncases=assignments=fibers=shifts=0
    for n in range(4):
        N=1<<n
        for S in range(1<<N):
            X=[x for x in range(N) if S>>x&1]
            expected=[(x,a,b,z) for x in X for a,b,z in [(0,0,0),(1,0,0),(0,1,x)]]
            actual=set()
            for x,a,b,z in product(range(N),(0,1),(0,1),range(N)):
                cnf=bool(S>>x&1) and not(a and b)
                for i in range(n):
                    xi=(x>>i)&1; zi=(z>>i)&1
                    cnf=cnf and (not zi or b) and (not zi or xi) and (zi or not b or not xi)
                gate=bool(S>>x&1) and not(a and b) and z==(x if b else 0)
                assert bool(cnf)==gate
                assignments+=1
                if cnf:actual.add((x,a,b,z))
            assert actual==set(expected) and len(actual)==len(expected)==3*len(X)
            ncases+=1;fibers+=len(expected)
            for dx,da,db,dz in product(range(N),(0,1),(0,1),range(N)):
                tr={(x^dx,a^da,b^db,z^dz) for x,a,b,z in actual}
                assert (tr==actual)==(not X or not(dx or da or db or dz))
                shifts+=1
    r=dict(truth_sets=ncases,cnf_assignment_checks=assignments,enumerated_models=fibers,translation_checks=shifts,status='pass')
    print(json.dumps(r,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(r,indent=2)+'\n')
if __name__=='__main__':run()
