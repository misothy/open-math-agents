#!/usr/bin/env python3
"""Exact R200 original factored polynomial, interleaved suffixes and cached row-major prover."""
import collections, importlib.util, itertools as it, json, random, sys
from pathlib import Path

def load(path):
    s=importlib.util.spec_from_file_location('r318',path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m

def run(source):
    M=load(source); Rng=random.Random(349351); stats=collections.Counter()
    def bits(j,l): return tuple(j>>t&1 for t in reversed(range(l)))
    def L(R,y,j): return R.prod(x if b else R.sub(R.c(1),x) for x,b in zip(y,bits(j,len(y))))
    def D(R,x,y):
        # Original archived R200 formula, independent of R318's equality expression.
        one=R.c(1); two=R.c(2)
        return R.sub(one,R.prod(R.add(R.sub(R.sub(one,a),b),R.mul(two,R.mul(a,b))) for a,b in zip(x,y)))
    def H(R,row,y): return R.sum(R.mul(R.c(w),L(R,y,j)) for j,w in row.items())
    def tails(row,l,missing): return sorted({tuple(bits(j,l)[t] for t in missing) for j in row})
    def direct(R,A,Y):
        return R.prod([*(D(R,Y[i],Y[j]) for i in range(len(A)) for j in range(i)),*(H(R,row,y) for row,y in zip(A,Y))])
    def oracle(R,A,assigned,where):
        n=len(A);l=(n-1).bit_length();fixed=dict(assigned);fixed[where]=(0,1)
        rest=[(i,t) for i in range(n) for t in range(l) if (i,t) not in fixed]
        vals=[]
        for b in it.product((0,1),repeat=len(rest)):
            y=fixed|{p:R.c(v) for p,v in zip(rest,b)}
            vals.append(direct(R,A,[[y[i,t] for t in range(l)] for i in range(n)]));stats['oracle_terms']+=1
        return R.sum(vals)
    def interleaved(R,A,assigned,where):
        n=len(A);l=(n-1).bit_length();fixed=dict(assigned);fixed[where]=(0,1)
        touched=[i for i in range(n) if any((i,t) in fixed for t in range(l))]; untouched=[i for i in range(n) if i not in touched]
        missing=[[t for t in range(l) if (i,t) not in fixed] for i in touched]
        pools=[tails(A[i],l,V) for i,V in zip(touched,missing)];T=1
        for pool in pools:T*=len(pool)
        stats['expected_tail_patterns']+=T;vals=[]
        for choice in it.product(*pools):
            Y=[]
            for i,V,b in zip(touched,missing,choice):
                row=dict(zip(V,map(R.c,b)));Y.append([fixed[i,t] if (i,t) in fixed else row[t] for t in range(l)])
            C=R.prod([*(H(R,A[i],y) for i,y in zip(touched,Y)),*(D(R,Y[i],Y[j]) for i in range(len(Y)) for j in range(i))])
            W=[R.prod(R.sub(R.c(1),L(R,y,j)) for y in Y) for j in range(n)]
            B=[{j:R.mul(R.c(a),W[j]) for j,a in A[i].items()} for i in untouched]
            vals.append(R.mul(C,M.rectangular(R,B,n,stats)));stats['tail_patterns']+=1
        return R.sum(vals)
    def interp_basis(R,n):
        out=[]
        for j in range(n+1):
            p=R.prod(((-a)%R.q,1) for a in range(n+1) if a!=j)
            inv=pow(R.ev(p,j),-1,R.q);out.append(R.mul(p,R.c(inv)))
        return out
    def cached(R,A,challenges):
        n=len(A);l=(n-1).bit_length();one=R.c(1);C=one;W=[one]*n;past=[];basis=interp_basis(R,n);prefix=[]
        for i in range(n):
            pr=[];actual_T=0
            for t in range(l):
                pool=tails(A[i],l,range(t+1,l));actual_T+=len(pool);values=[]
                for z in range(n+1):
                    terms=[]
                    for tail in pool:
                        y=pr+[R.c(z)]+list(map(R.c,tail));c=R.prod([H(R,A[i],y),*(D(R,x,y) for x in past)])
                        w=[R.mul(W[j],R.sub(one,L(R,y,j))) for j in range(n)]
                        B=[{j:R.mul(R.c(a),w[j]) for j,a in row.items()} for row in A[i+1:]]
                        terms.append(R.mul(c,M.rectangular(R,B,n,stats)));stats['cached_injections']+=1
                    values.append(R.mul(C,R.sum(terms)))
                msg=R.sum(R.mul(v,b) for v,b in zip(values,basis));expect=M.message(R,A,prefix,i,t,stats)
                assert msg==expect,(n,i,t,msg,expect);stats['cached_messages']+=1
                if n<=4:
                    fixed={(a,b):prefix[a*l+b] for a in range(n) for b in range(l) if a*l+b<len(prefix)}
                    assert msg==oracle(R,A,fixed,(i,t));stats['cached_original_checks']+=1
                v=R.c(challenges[i*l+t]);pr.append(v);prefix.append(v)
            assert actual_T<=min(len(A[i])*l,(1<<l)-1);stats['cached_tails']+=actual_T
            C=R.prod([C,H(R,A[i],pr),*(D(R,x,pr) for x in past)])
            W=[R.mul(W[j],R.sub(one,L(R,pr,j))) for j in range(n)];past.append(pr)
            assert C==direct(R,A[:i+1],past);stats['cache_scalar_checks']+=1
        assert C==direct(R,A,past);stats['cached_transcripts']+=1
    mods=[0,2,3,4,6,8,17,101]
    for case in range(120):
        n=2 if case<20 else 3 if case<65 else 4;l=(n-1).bit_length();R=M.Ring(mods[case%len(mods)])
        A=[{j:Rng.randrange(-3,4) for j in Rng.sample(range(n),Rng.randrange(n+1))} for i in range(n)]
        if case%3==0:A=[{j:Rng.choice([-1,1,2]) for j in Rng.sample(range(n),Rng.randrange(1,min(2,n)+1))} for i in range(n)]
        order=list(it.product(range(n),range(l)));Rng.shuffle(order);assigned={}
        claim=M.injection(R,[{j:R.c(w) for j,w in row.items()} for row in A],n)
        for where in order:
            p=interleaved(R,A,assigned,where);q=oracle(R,A,assigned,where);assert p==q,(n,where,p,q)
            assert len(p)<=n+1;assert R.c(R.ev(p,0)+R.ev(p,1))==claim
            if len(p)>2:stats['nonlinear']+=1
            z=Rng.randrange(-2,6);assigned[where]=R.c(z);claim=R.c(R.ev(p,z));stats['interleaved_messages']+=1
        assert claim==direct(R,A,[[assigned[i,t] for t in range(l)] for i in range(n)]);stats['interleaved_transcripts']+=1
    for case in range(48):
        n=2+case%7;l=(n-1).bit_length();R=M.Ring(17 if case%2 else 101)
        A=[{j:Rng.randrange(-2,4) for j in Rng.sample(range(n),Rng.randrange(1,(n if i<case%3 else min(n,2))+1))} for i in range(n)]
        cached(R,A,[Rng.randrange(2,R.q) for _ in range(n*l)])
    assert stats['expected_tail_patterns']==stats['tail_patterns']
    # Distinct supported labels sharing the same remaining suffix must not be double counted.
    assert tails({0:1,2:1},2,[1])==[(0,)];stats['controls']+=1
    # Original D at non-Boolean values need not agree with Boolean distinctness of chosen labels.
    R=M.Ring(5);assert D(R,[R.c(2)],[R.c(3)])!=R.c(0);stats['controls']+=1
    return dict(sorted(stats.items()))
if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1])),sort_keys=True))
