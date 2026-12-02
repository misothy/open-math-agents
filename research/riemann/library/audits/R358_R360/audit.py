#!/usr/bin/env python3
"""Independent permutation enumeration for R358–360; exact combinatorial checks.
Entropy checks use float logs only as a finite numerical check of the written proof.
"""
from collections import Counter
from itertools import permutations
from math import comb, factorial, log, sqrt, exp
import random, json

stats=Counter()

def entropy(x):
    return -sum(t*log(t) for t in (x,1-x) if t)

def stripe(n,m):
    k,t=divmod(m,n)
    if k==n:return 1
    # no extra red row: T must leave a blue column outside T;
    # extra red row: T must intersect the t red columns.
    C=lambda a,b:comb(a,b) if 0<=b<=a else 0
    return C(n,k)-C(t,k-(n-t))+C(n,k+1)-C(n-t,k+1)

def inspect(n,mask,ps,record=None):
    M=mask.bit_count(); Q=factorial(n)
    rc=[((mask>>(i*n))&((1<<n)-1)).bit_count() for i in range(n)]
    cc=[sum((mask>>(i*n+j))&1 for i in range(n)) for j in range(n)]
    signatures=Counter(); first=second=0
    for p in ps:
        R=T=0
        for i,j in enumerate(p):
            if mask>>(i*n+j)&1:R|=1<<i;T|=1<<j
        signatures[R,T]+=1;k=R.bit_count();first+=k;second+=k*k
    assert first*n==M*Q
    assert (second*Q-first*first)*n*n*(n-1)==Q*Q*(n*n*M-n*(sum(x*x for x in rc)+sum(x*x for x in cc))+M*M)
    assert (second*Q-first*first)*n*n*(n-1)<=Q*Q*M*(n*n-M)
    # The upper variance equality is exactly row and column regularity.
    assert ((second*Q-first*first)*n*n*(n-1)==Q*Q*M*(n*n-M)) == (len(set(rc))==len(set(cc))==1)
    stats['exact_moment_checks']+=3;stats['variance_equality_checks']+=1
    r=len(signatures);weighted=0;conditional_entropy=0.0;sig_entropy=0.0
    for (R,T),count in signatures.items():
        k=R.bit_count();assert k==T.bit_count();assert count<=factorial(k)*factorial(n-k)
        weighted+=count*comb(n,k)
        p=count/Q;conditional_entropy+=p*log(comb(n,k));sig_entropy-=p*log(p)
    assert r*Q>=weighted
    assert log(r)+1e-10>=sig_entropy>=conditional_entropy-1e-10
    a=M/(n*n);lower=n*entropy(a)-n/(n-1)-log(4)-0.5*log(1+n*a*(1-a))
    assert log(r)+1e-10>=lower
    assert sig_entropy+1e-10>=lower
    if M%n==0:
        # uniform absolute-constant bound at integral row densities
        assert r+1e-10>=exp(-2)/(4*sqrt(3))*comb(n,M//n)
        stats['grid_density_checks']+=1
    if mask==(1<<M)-1:
        assert r==stripe(n,M);stats['stripe_checks']+=1
    if record is not None:record[M]=min(record.get(M,r),r)
    stats['cuts']+=1;stats['permutation_iterations']+=Q;stats['block_capacity_checks']+=r;stats['entropy_checks']+=3
    return r

def parts(total,lo=1):
    if not total:yield ();return
    for i in range(lo,total+1):
        for p in parts(total-i,i):yield (i,)+p

def grouping(N,p):
    if sum(p)*3<N or any(2*x>N for x in p):return
    candidates=[x for x in p if N<=3*x<=2*N]
    if candidates:group=candidates[0]
    else:
        group=0
        for x in p:
            group+=x
            if 3*group>=N:break
    assert N<=3*group<=2*N
    stats['separator_grouping_checks']+=1

def main():
    rng=random.Random(358360); min_profiles={}
    for n in range(2,5):
        ps=list(permutations(range(n)));record={}
        for mask in range(1<<(n*n)):inspect(n,mask,ps,record)
        min_profiles[str(n)]=[record[m] for m in range(n*n+1)]
        for m,v in record.items():assert v==stripe(n,m)
        stats['exact_extremal_profile_entries']+=len(record)
    for n,reps in [(5,100),(6,60),(7,30),(8,12)]:
        ps=list(permutations(range(n)))
        for _ in range(reps):
            m=rng.randrange(n*n+1);mask=sum(1<<j for j in rng.sample(range(n*n),m));inspect(n,mask,ps)
        for m in sorted({0,1,n,n*n//3,n*n//2,n*n-1,n*n}):inspect(n,(1<<m)-1,ps)
        # cyclic regular matrices attain the variance upper bound, not row stripes.
        for d in range(n+1):
            mask=sum(1<<(i*n+j) for i in range(n) for j in range(n) if (j-i)%n<d)
            inspect(n,mask,ps);stats['regular_variance_witnesses']+=1
    for n in [16,32,64,128,256,512]:
        for k in range(n+1):
            a=k/n;v=n*a*(1-a);lc=log(comb(n,k))
            assert lc+1e-10>=n*entropy(a)-log(4)-0.5*log(1+v)
            if 0<k<n:assert lc<=n*entropy(a)-0.5*log(v)+1e-10
            stats['binomial_scale_checks']+=1
    for N in range(1,33):
        for outside in range((N+2)//3,N+1):
            for p in parts(outside):grouping(N,p)
    # Negative control: max-block and total-rank objectives are distinct.
    # Balanced n=6: blue 4x4 block plus two cross cells. Signature using
    # the red 2x2 block has 2!*4!=48 permutations, vs row-stripe 3!^2=36.
    n=6;ps=list(permutations(range(n)))
    blue=sum(1<<(i*n+j) for i in range(2,n) for j in range(2,n)) | (1<<2) | (1<<3)
    red=((1<<(n*n))-1)^blue
    assert red.bit_count()==blue.bit_count()==18
    ss=Counter((sum(1<<i for i,j in enumerate(p) if red>>(i*n+j)&1),sum(1<<j for i,j in enumerate(p) if red>>(i*n+j)&1)) for p in ps)
    assert ss[3,3]==48>factorial(3)**2 and len(ss)>comb(6,3)
    stats['negative_controls']+=1
    print(json.dumps({'counts':dict(sorted(stats.items())),'minimum_rank_profiles':min_profiles},sort_keys=True))
if __name__=='__main__':main()
