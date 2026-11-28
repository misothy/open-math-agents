"""Independent audit of R184 actual clauses and tensor evaluations over F3."""
from itertools import product
from random import Random
from math import prod
from pathlib import Path
import json
import numpy as np

def block_clauses(width, weights, offset, t):
    out=[]
    for pat,w in zip(product((0,1), repeat=width), weights):
        block=tuple((offset+i,1-v) for i,v in enumerate(pat))
        if w==0: out.append(block+((t,1),));out.append(block+((t,0),))
        elif w==1:out.append(block+((t,0),))
    return out

def sat(clauses,x):return all(any(x[i]==v for i,v in c) for c in clauses)

def main():
    rng=Random(230);local=0;tables=0
    for b in (0,1,2,3):
        pats=list(product((0,1),repeat=b))
        ws=product(range(3),repeat=len(pats)) if b<=2 else (tuple(rng.randrange(3) for _ in pats) for _ in range(500))
        for w in ws:
            cs=block_clauses(b,w,0,b)
            assert len(cs)<=2*2**b and all(len(c)==b+1 for c in cs)
            for i,z in enumerate(pats):
                assert sum(sat(cs,z+(t,)) for t in (0,1))==w[i];local+=1
            tables+=1
    integrated=0;assignment_checks=0
    for _ in range(300):
        r=rng.randrange(1,7);width=rng.randrange(1,4);w=rng.randrange(0,4)
        blocks=[min(width,r-i) for i in range(0,r,width)];B=len(blocks)
        weights=[tuple(rng.randrange(3) for _ in range(2**b)) for b in blocks]
        base=[tuple((rng.randrange(r+w),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(0,8))]
        ext=base[:];off=0
        for j,(b,ws) in enumerate(zip(blocks,weights)):
            ext.extend(block_clauses(b,ws,off,r+w+j));off+=b
        expect=0
        for z in product((0,1),repeat=r):
            c=sum(sat(base,z+u) for u in product((0,1),repeat=w));off=0;factors=[]
            for b,ws in zip(blocks,weights):
                idx=sum(v*2**(b-1-i) for i,v in enumerate(z[off:off+b]));factors.append(ws[idx]);off+=b
            expect+=c*prod(factors)
        got=sum(sat(ext,x) for x in product((0,1),repeat=r+w+B));assignment_checks+=2**(r+w+B)
        assert got==expect;integrated+=1
    tensors=0;evals=0; minima={}
    for B in (1,2,3):
        seeds=list(product(range(2),repeat=B));all_w=np.array(list(product(range(3),repeat=2*B)),dtype=np.int16).reshape(-1,B,2)
        M=np.array([np.prod([all_w[:,j,s[j]] for j in range(B)],axis=0)%3 for s in seeds],dtype=np.int16)
        count=0;minimum=len(all_w);tight=0
        coeffs=list(product(range(3),repeat=len(seeds)))
        for i in range(0,len(coeffs),256):
            C=np.array(coeffs[i:i+256],dtype=np.int16);vals=(C@M)%3;nn=np.count_nonzero(vals,axis=1);nz=np.any(C,axis=1)
            expected=2**B*3**B
            assert np.all(nn[nz]>=expected) and np.all(nn[~nz]==0)
            minimum=min(minimum,int(nn[nz].min()));tight+=int(np.sum(nn[nz]==expected));count+=len(C);evals+=len(C)*len(all_w)
        assert minimum==2**B*3**B
        minima[str(B)]={'tensors':count,'evaluations_per_tensor':len(all_w),'min_nonzero_evaluations':minimum,'tight_nonzero_tensors':tight};tensors+=count
    out=dict(block_tables=tables,local_block_pattern_checks=local,integrated_cnf_instances=integrated,expanded_assignment_enumerations=assignment_checks,coefficient_tensors=tensors,tensor_evaluations=evals,probability_details=minima,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
