from itertools import permutations
from fractions import Fraction
from random import Random
import json
from pathlib import Path

def subs(mask):
    s=mask
    while True:
        yield s
        if not s:break
        s=(s-1)&mask

def signature(n,bits):
    rows=cols=0
    while bits:
        v=bits&-bits; bits-=v
        i,j=divmod(v.bit_length()-1,n)
        if rows>>i&1 or cols>>j&1:return None
        rows|=1<<i;cols|=1<<j
    return rows,cols

def rank(mat,p=None):
    a=[[Fraction(x) if p is None else x%p for x in r] for r in mat]
    r=0
    for j in range(len(a[0]) if a else 0):
        pivot=next((i for i in range(r,len(a)) if a[i][j]),None)
        if pivot is None:continue
        a[r],a[pivot]=a[pivot],a[r]
        v=a[r][j];inv=1/v if p is None else pow(v,-1,p)
        a[r]=[(x*inv if p is None else x*inv%p) for x in a[r]]
        for i in range(r+1,len(a)):
            if a[i][j]:
                k=a[i][j];a[i]=[(x-k*y if p is None else (x-k*y)%p) for x,y in zip(a[i],a[r])]
        r+=1
        if r==len(a):break
    return r

def main():
    rng=Random(228);partitions=entries=ranks=large_partitions=large_checks=protocol_checks=0
    for n in range(1,4):
        full=(1<<(n*n))-1;allrc=(1<<n)-1
        perms={sum(1<<(i*n+j) for i,j in enumerate(p)) for p in permutations(range(n))}
        sig={a:signature(n,a) for a in range(full+1)}
        for mask in range(full+1):
            left=list(subs(mask));right=list(subs(full^mask));feasible={sig[p&mask] for p in perms}
            matrix=[]
            for a in left:
                row=[]
                for b in right:
                    expected=int(a|b in perms)
                    x,y=sig[a],sig[b]
                    predicted=int(x is not None and y is not None and x in feasible and x==(allrc^y[0],allrc^y[1]))
                    assert expected==predicted
                    entries+=1;row.append(expected)
                matrix.append(tuple(row))
            # Removing duplicate rows and duplicate columns cannot change rank.
            small=list(dict.fromkeys(matrix));small=list(zip(*dict.fromkeys(zip(*small))))
            assert len({r for r in matrix if any(r)})==len(feasible)
            for p in (None,2,3,5):
                assert rank(small,p)==len(feasible);ranks+=1
            # Distinct messages exactly distinguish distinct rows.
            messages={sig[a] if sig[a] in feasible else None for a in left}
            assert len(messages)==len(set(matrix));protocol_checks+=1
            partitions+=1
    n=4;full=(1<<(n*n))-1
    perms=[sum(1<<(i*n+j) for i,j in enumerate(p)) for p in permutations(range(n))]
    for mask in range(full+1):
        reps={signature(n,p&mask):(p&mask,p& (full^mask)) for p in perms}
        for s,(a,b) in reps.items():
            for t,(c,d) in reps.items():
                assert ((a|d) in perms)==(s==t);large_checks+=1
        large_partitions+=1
    result=dict(exhaustive_small_partitions=partitions,communication_entries=entries,rank_comparisons=ranks,one_way_message_checks=protocol_checks,four_by_four_partitions=large_partitions,identity_minor_checks=large_checks,status='pass')
    print(json.dumps(result,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
