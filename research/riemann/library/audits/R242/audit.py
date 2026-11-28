"""Independent tests for R242. Standard library only, no Lean-derived code."""
from itertools import product, combinations
from collections import Counter
from math import ceil
import random


def mul(a,b,h,poly):
    z=0
    while b:
        if b&1: z^=a
        b>>=1; a<<=1
        if a>>h: a^=poly
    return z

def eval_poly(coeff,a,h,poly):
    y=0
    for c in reversed(coeff): y=mul(y,a,h,poly)^c
    return y

def inv(a,h,poly):
    return next(b for b in range(1,1<<h) if mul(a,b,h,poly)==1)

def coeffs(x,h,k):return [(x>>(h*i))&((1<<h)-1) for i in range(k)]

def projective_test():
    checks=cases=0
    for h,poly in [(2,7),(3,11),(4,19)]:
        q=1<<h
        for k in range(2,min(q,4)):
            # Search for a monic degree-k polynomial with no F_q root.
            g=next(c+(1,) for c in product(range(q),repeat=k) if all(eval_poly(c+(1,),a,h,poly) for a in range(q)))
            denom=[inv(eval_poly(g,a,h,poly),h,poly) for a in range(q)]
            # Representatives have degree <=k, constant coefficient 0.
            # g(0) !=0 ensures this subspace meets span(g) only at zero.
            n=min(h*k,8); worst=0
            for u in range(1,1<<n):
                c=[0]+coeffs(u,h,k)
                vals=[mul(eval_poly(c,a,h,poly),denom[a],h,poly) for a in range(q)]+[c[-1]]
                m=max(Counter(vals).values());assert m<=k;worst=max(worst,m);checks+=q
            assert worst==k,(h,k,n,worst)
            cases+=1
    return cases,checks

def code_equivalence():
    # Four inputs are the F2^2 group; q=2, t=3. Enumerate every payload map.
    # All words (including duplicates) retained as labelled words.
    n,q,t=4,2,3;tags=[0,1,2];cases=shifts=0
    for flat in product(range(q),repeat=n*t):
        f=[flat[i*t:(i+1)*t] for i in range(n)]
        M=max(Counter(a^b for a,b in zip(f[x],f[y])).most_common(1)[0][1] for x,y in combinations(range(n),2))
        d=min(sum((f[x][i]^c)!=(f[y][i]^e) for i in range(t)) for x,y in combinations(range(n),2) for c,e in product(range(q),repeat=2))
        assert d==t-M
        E={(x,tg,f[x][i]) for x in range(n) for i,tg in enumerate(tags)}
        worst=0
        for u,a,v in product(range(n),range(4),range(q)):
            if not (u or a or v):continue
            # All nonempty original solution sets.
            for s in range(1,1<<n):
                B={e for e in E if (s>>e[0])&1}
                hits=sum((x^u,tg^a,p^v) in B for x,tg,p in B)
                assert hits*t<=max(2,M)*len(B)
                if hits*t==max(2,M)*len(B):worst=1
                shifts+=1
        assert worst;cases+=1
    return cases,shifts

def long_tags():
    checks=cases=0
    for h,poly in [(1,3),(2,7),(3,11)]:
        q=1<<h
        for k in range(1,4):
            for t in [q**k,2*q**k,3*q**k]:
                if t<2:continue
                # enumerate all q^k coefficient vectors, repeated equally
                for u in range(1,q**k):
                    c=coeffs(u,h,k);cnt=Counter()
                    for a in range(t):
                        b=coeffs(a%(q**k),h,k);z=0
                        for x,y in zip(c,b):z^=mul(x,y,h,poly)
                        cnt[z]+=1
                    assert set(cnt.values())=={t//q} and len(cnt)==q
                    checks+=1
                cases+=1
        for t in range(2,5*q+3):
            for u in range(1,q):
                cnt=Counter(mul(u,i%q,h,poly) for i in range(t))
                assert max(cnt.values())==ceil(t/q);checks+=1
            cases+=1
    return cases,checks

class Circuit:
    def __init__(self,n,s):
        self.n=n;self.s=s;self.size=n+s;self.gates=[];self.F=[]
    def gate(self,op,a,b):
        self.size+=1;z=self.size;self.gates.append((op,a,b,z))
        for x,y,w in product((0,1),repeat=3):
            v={'and':x&y,'xor':x^y,'or':x|y}[op]
            if w!=v:self.F.append(tuple(-i if bit else i for i,bit in zip((a,b,z),(x,y,w))))
        return z
    def zero(self):
        self.size+=1;z=self.size;self.F.append((-z,));self.gates.append(('zero',0,0,z));return z
    def reduce(self,op,items):
        if not items:return self.zero()
        v=items[0]
        for a in items[1:]:v=self.gate(op,v,a)
        return v
    def restrict_tag(self,bits,t):
        # Prefix of the one bits in the threshold; no NOT gates needed.
        if t==1<<len(bits):return
        prefix=None
        for i in reversed(range(len(bits))):
            a=bits[i]
            if (t>>i)&1:
                prefix=a if prefix is None else self.gate('and',prefix,a)
            else:self.F.append((-a,) if prefix is None else (-prefix,-a))
        self.F.append((-prefix,))
    def field_mul(self,A,B,h,poly):
        z=[self.reduce('xor',[self.gate('and',A[i],B[j]) for i in range(h) for j in range(h) if i+j==d]) for d in range(2*h-1)]
        for d in reversed(range(h,2*h-1)):
            for i in range(h):
                if (poly>>i)&1:z[d-h+i]=self.gate('xor',z[d-h+i],z[d])
        return z[:h]
    def run(self,x,a):
        v=[0]+[(x>>i)&1 for i in range(self.n)]+[(a>>i)&1 for i in range(self.s)]
        for op,i,j,z in self.gates:
            assert len(v)==z
            v.append({'and':v[i]&v[j],'xor':v[i]^v[j],'or':v[i]|v[j],'zero':0}[op])
        return v

def build(n,h,t,poly,s_poly):
    s=(t-1).bit_length();C=Circuit(n,s);bits=list(range(n+1,n+s+1));C.restrict_tag(bits,t)
    active=C.reduce('or',bits);mask=[C.gate('and',active,i+1) for i in range(n)];zero=C.zero()
    mask += [zero]*((-n)%h);k=len(mask)//h
    alpha=bits+[zero]*(h-s)
    cube=C.field_mul(C.field_mul(bits,bits,s,s_poly),bits,s,s_poly)
    v=[zero]*h
    for i in reversed(range(k)):
        v=C.field_mul(v,alpha,h,poly)
        v=[C.gate('xor',a,b) for a,b in zip(v,mask[i*h:(i+1)*h])]
    payload=C.field_mul(v,alpha,h,poly)
    return C,cube,payload

def sat(F,v):return all(any(v[abs(l)]==(l>0) for l in c) for c in F)

def unit(F,n,seed):
    a=dict(seed)
    while True:
        changed=False
        for c in F:
            if any(abs(l) in a and a[abs(l)]==(l>0) for l in c):continue
            free=set(l for l in c if abs(l) not in a)
            if not free:return None
            if len(free)==1:
                l=free.pop();a[abs(l)]=int(l>0);changed=True
        if not changed:return a

def compact_audit():
    rows=zero=invalid=unique=cases=tagchecks=0;sizes=[]
    pol={1:3,2:7,3:11,4:19}
    for n,h,t in [(1,2,3),(3,2,4),(5,3,5),(6,3,7),(7,4,9),(8,4,16)]:
        s=(t-1).bit_length();C,cube,payload=build(n,h,t,pol[h],pol[s]);tags=set();k=ceil(n/h)
        for x in range(1<<n):
            for a in range(1<<s):
                v=C.run(x,a);assert sat(C.F,v)==(a<t)
                if a>=t:invalid+=1;continue
                p=sum(v[j]<<i for i,j in enumerate(payload));assert p==eval_poly([0]+coeffs(x,h,k),a,h,pol[h]);rows+=1
                c=sum(v[j]<<i for i,j in enumerate(cube));assert c==mul(mul(a,a,s,pol[s]),a,s,pol[s]);tags.add(a|(c<<s))
                seed={j:v[j] for j in range(1,n+s+1)};u=unit(C.F,C.size,seed)
                assert u is not None and len(u)==C.size and all(u[j]==v[j] for j in u);unique+=1
                if a==0:
                    assert not any(v[n+1:]);assert all(any(abs(l)>n and l<0 for l in c) for c in C.F);zero+=1
        for d in range(1,1<<(2*s)):
            assert sum((a^d) in tags for a in tags)<=2;tagchecks+=1
        sizes.append((n,h,t,C.size-n,len(C.F)));cases+=1
    return cases,rows,invalid,unique,zero,tagchecks,sizes

if __name__=='__main__':
    print('projective cases, comparisons:',projective_test(),flush=True)
    print('exact coding equivalence maps, global shift tests:',code_equivalence(),flush=True)
    print('long-tag cases, nonzero-difference checks:',long_tags(),flush=True)
    print('compact cases, valid, invalid, unique, zero, tag checks, sizes:',compact_audit(),flush=True)
