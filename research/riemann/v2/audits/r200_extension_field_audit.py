#!/usr/bin/env python3
"""Focused R200/R351 closure audit: actual extension-field interpolation.
Usage: python3 r200_extension_field_audit.py path/to/audits/R316_R318/audit.py
Reference implementation, not a Lean verdict or asymptotic benchmark.
"""
import collections, importlib.util, itertools as it, json, random, sys
from pathlib import Path


class Field:
    def __init__(self, p, modulus):
        self.p, self.modulus = p, tuple(modulus)
        self.d = len(modulus) - 1
        self.q = p ** self.d
        assert modulus[-1] == 1
        self.digits = [tuple((a // p**i) % p for i in range(self.d)) for a in range(self.q)]
        self.add = [[self.encode((x+y) % p for x, y in zip(a,b)) for b in self.digits] for a in self.digits]
        self.neg = [self.encode((-x) % p for x in a) for a in self.digits]
        self.mul = [[self._multiply(a,b) for b in self.digits] for a in self.digits]
        self.inv = [None] + [next(b for b in range(1,self.q) if self.mul[a][b] == 1) for a in range(1,self.q)]

    def encode(self, digits):
        return sum(x*self.p**i for i,x in enumerate(digits))

    def integer(self, n):
        return n % self.p

    def _multiply(self,a,b):
        p,d = self.p,self.d
        v = [0]*(2*d-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): v[i+j]=(v[i+j]+x*y)%p
        for k in range(2*d-2,d-1,-1):
            x=v[k]
            for j in range(d): v[k-d+j]=(v[k-d+j]-x*self.modulus[j])%p
        return self.encode(v[:d])

    def validate(self, stats):
        q,A,M = self.q,self.add,self.mul
        for a in range(q):
            assert A[a][0]==a and M[a][1]==a and M[a][0]==0
            assert A[a][self.neg[a]]==0
            if a:
                assert M[a][self.inv[a]]==1
                assert sum(M[a][b]==1 for b in range(q))==1
            for b in range(q):
                assert A[a][b]==A[b][a] and M[a][b]==M[b][a]
                for c in range(q):
                    assert A[A[a][b]][c]==A[a][A[b][c]]
                    assert M[M[a][b]][c]==M[a][M[b][c]]
                    assert M[a][A[b][c]]==A[M[a][b]][M[a][c]]
                    stats['field_triples']+=1


class Poly:
    """Tuples of encoded extension-field coefficients; constants are encoded."""
    def __init__(self,F): self.F=F;self.q=F.q
    def norm(self,v):
        a=list(v)
        while len(a)>1 and a[-1]==0:a.pop()
        return tuple(a)
    def c(self,x): return (x,)
    def add(self,a,b):
        A=self.F.add
        return self.norm(A[a[i] if i<len(a) else 0][b[i] if i<len(b) else 0] for i in range(max(len(a),len(b))))
    def neg(self,a):return self.norm(self.F.neg[x] for x in a)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):
        A,M=self.F.add,self.F.mul;v=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):v[i+j]=A[v[i+j]][M[x][y]]
        return self.norm(v)
    def prod(self,seq):
        v=(1,)
        for a in seq:v=self.mul(v,a)
        return v
    def sum(self,seq):
        v=(0,)
        for a in seq:v=self.add(v,a)
        return v
    def ev(self,a,z):
        A,M=self.F.add,self.F.mul;v=0
        for x in reversed(a):v=A[M[v][z]][x]
        return v


def load(p):
    spec=importlib.util.spec_from_file_location('r318',p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m


def bits(j,l):return tuple(j>>i&1 for i in reversed(range(l)))
def L(R,y,j):return R.prod(v if b else R.sub((1,),v) for v,b in zip(y,bits(j,len(y))))
def D(R,x,y):
    # Original R200 expression, NOT the alternative expression used in R318.
    two=R.c(R.F.integer(2));one=(1,)
    return R.sub(one,R.prod(R.add(R.sub(R.sub(one,a),b),R.mul(two,R.mul(a,b))) for a,b in zip(x,y)))
def H(R,row,y):return R.sum(R.mul(R.c(w),L(R,y,j)) for j,w in row.items())
def direct(R,A,Y):
    return R.prod([*(D(R,Y[i],Y[j]) for i in range(len(A)) for j in range(i)),*(H(R,row,y) for row,y in zip(A,Y))])
def brute(R,A,prefix):
    n=len(A);l=(n-1).bit_length()
    return R.sum(direct(R,A,[v[i*l:(i+1)*l] for i in range(n)]) for s in it.product((0,1),repeat=n*l-len(prefix)-1) for v in [prefix+[(0,1)]+[(x,) for x in s]])
def basis(R,n,stats):
    # These are n+1 DISTINCT field elements, not the integer embeddings.
    points=list(range(n+1));out=[]
    assert len(set(points))==n+1 and R.q>n
    for a in points:
        p=R.prod((R.F.neg[b],1) for b in points if a!=b)
        d=R.ev(p,a);assert d!=0
        out.append(R.mul(p,R.c(R.F.inv[d])))
    for i,p in enumerate(out):
        for j,a in enumerate(points):
            assert R.ev(p,a)==(i==j);stats['basis_checks']+=1
    return points,out


def cached(M,R,A,challenge,stats):
    n=len(A);l=(n-1).bit_length();one=(1,);C=one;W=[one]*n;past=[];prefix=[]
    points,bs=basis(R,n,stats)
    claim=M.injection(R,[{j:R.c(w) for j,w in row.items()} for row in A],n)
    for i in range(n):
        pr=[]
        for t in range(l):
            pool=sorted({bits(j,l)[t+1:] for j in A[i]})
            values=[]
            for z in points:
                terms=[]
                for tail in pool:
                    y=pr+[R.c(z)]+[R.c(x) for x in tail]
                    c=R.prod([H(R,A[i],y),*(D(R,x,y) for x in past)])
                    w=[R.mul(W[j],R.sub(one,L(R,y,j))) for j in range(n)]
                    rows=[{j:R.mul(R.c(a),w[j]) for j,a in row.items()} for row in A[i+1:]]
                    terms.append(R.mul(c,M.rectangular(R,rows,n,stats)))
                    stats['cached_injections']+=1
                values.append(R.mul(C,R.sum(terms)))
            msg=R.sum(R.mul(v,b) for v,b in zip(values,bs))
            # Symbolic computation uses the earlier, noninterpolated actual algorithm.
            symbolic=M.message(R,A,prefix,i,t,stats)
            assert msg==symbolic,(R.q,n,i,t,msg,symbolic)
            stats['symbolic_comparisons']+=1
            if n<=4:
                assert msg==brute(R,A,prefix),(R.q,n,i,t)
                stats['independent_original_comparisons']+=1
                stats['boolean_suffix_terms']+=1<<(n*l-len(prefix)-1)
            assert len(msg)<=n+1
            assert R.F.add[R.ev(msg,0)][R.ev(msg,1)]==claim[0]
            for z in range(R.q):
                assert R.ev(msg,z)==R.ev(symbolic,z)
                stats['all_field_evaluations']+=1
            stats['nonlinear_messages']+=len(msg)>2
            z=challenge[i*l+t];claim=R.c(R.ev(msg,z));v=R.c(z);pr.append(v);prefix.append(v)
            stats['nonprime_challenges']+=z>=R.F.p
        C=R.prod([C,H(R,A[i],pr),*(D(R,x,pr) for x in past)])
        W=[R.mul(W[j],R.sub(one,L(R,pr,j))) for j in range(n)];past.append(pr)
        assert C==direct(R,A[:i+1],past);stats['cache_checks']+=1
    assert C==claim==direct(R,A,past);stats['transcripts']+=1


def run(source):
    M=load(source);rng=random.Random(200351);stats=collections.Counter()
    fields=[(2,[1,1,1]),(2,[1,1,0,1]),(3,[1,0,1]),(2,[1,1,0,0,1]),(5,[2,0,1]),(3,[1,2,0,1])]
    for p,poly in fields:
        F=Field(p,poly);F.validate(stats);R=Poly(F);stats['fields']+=1
        # Characteristic-specific embedding check; integer 2 must not mean the encoded element 2.
        assert R.c(F.integer(2))==R.add((1,),(1,))
        for case in range(12):
            n=2+case%min(5,F.q-2);l=(n-1).bit_length()
            # Force structural feasible cases, but allow zero numerical support weights.
            perm=list(range(n));rng.shuffle(perm);A=[]
            for i,j in enumerate(perm):
                k=rng.randrange(1,(n if i<case%3 else min(n,2))+1)
                support={j}|set(rng.sample([x for x in range(n) if x!=j],k-1))
                A.append({v:rng.randrange(1,F.q) if v==j else rng.randrange(F.q) for v in sorted(support)})
            # Include random non-Boolean extension elements; avoid forced prime subfield schedules.
            challenge=[rng.randrange(2,F.q) for _ in range(n*l)]
            cached(M,R,A,challenge,stats);stats['q_'+str(F.q)]+=1
    # Irreducible modulus validation above requires inverses; demonstrate failure for a reducible polynomial.
    try:Field(2,[0,0,1])
    except StopIteration:stats['negative_controls']+=1
    else:raise AssertionError('reducible modulus accepted')
    assert stats['nonprime_challenges']>0 and stats['nonlinear_messages']>0
    return dict(sorted(stats.items()))

if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1])),sort_keys=True))
