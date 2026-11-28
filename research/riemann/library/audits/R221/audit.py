"""Finite audit of R221 weighted layered graphs, reversal and deletion game."""
from itertools import product, combinations
from random import Random
from fractions import Fraction
from math import comb
import json
from pathlib import Path

def forward(fs,a):
    hist=[]
    for f in fs:
        b=f[a];hist.append((a,b));a=b
    return a,tuple(hist)

def backwards(fs,start,end,d):
    paths=[(end,())]
    for f in reversed(fs):
        paths=[(p,h+((q,p),)) for q,h in paths for p in range(d) if f[p]==q]
    return [h for p,h in paths if p==start]

def main():
    reverse_checks=weighted_checks=0
    for d,maxlen in [(2,5),(3,3)]:
        funcs=list(product(range(d),repeat=d))
        for n in range(maxlen+1):
            for fs in product(funcs,repeat=n):
                for a in range(d):
                    end,h=forward(fs,a)
                    for b in range(d):
                        assert backwards(fs,a,b,d)==([tuple((v,u) for u,v in reversed(h))] if end==b else [])
                        reverse_checks+=1
    r=Random(221)
    for _ in range(300):
        d=r.randrange(1,5);n=r.randrange(0,7)
        es=[[[r.randrange(-3,4) for _ in range(d)] for _ in range(d)] for _ in range(n)]
        term=[r.randrange(-3,4) for _ in range(d)]
        for mod in (None,2,7):
            tab=term[:]
            for e in reversed(es):
                tab=[sum(e[a][b]*tab[b] for b in range(d)) for a in range(d)]
                if mod:tab=[x%mod for x in tab]
            for a in range(d):
                val=0
                for seq in product(range(d),repeat=n):
                    w=1;p=a
                    for e,b in zip(es,seq):w*=e[p][b];p=b
                    val+=w*term[p]
                assert (val if mod is None else val%mod)==(tab[a] if mod is None else tab[a]%mod)
                weighted_checks+=1
    deletion_checks=0
    for N in range(1,11):
        U=range(N)
        for h in range(1,N+1):
            D=[set(s) for s in combinations(U,h)]
            for L in range(N+1):
                miss=Fraction(comb(N-L,h),comb(N,h))
                p=1/(1+miss)
                for S in combinations(U,L):
                    actual=Fraction(sum(not(set(S)&d) for d in D),len(D))
                    assert actual==miss
                    deletion_checks+=1
                assert p==1-p*miss
                assert (p>=Fraction(2,3))==(miss<=Fraction(1,2))
                deletion_checks+=2
    result=dict(reverse_history_checks=reverse_checks,weighted_path_sum_checks=weighted_checks,deletion_frontier_checks=deletion_checks,total=reverse_checks+weighted_checks+deletion_checks,status='pass')
    print(json.dumps(result,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':main()
