"""Finite-field tag/payload minimax audit; independent explicit CNF circuit check."""
from itertools import product
import random
from audit import sat

def mul(a,b,h,poly):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a>>h:a^=poly
    return z

def evaluate(x,h,k,a,poly):
    y=0
    for i in reversed(range(k)):
        y=mul(y,a,h,poly)^((x>>(i*h))&((1<<h)-1))
    return mul(y,a,h,poly)

def fiber(x,h,k,t,poly):
    return [(0,0)]+[(1<<(j-1),evaluate(x,h,k,j,poly)) for j in range(1,t)]

def field_audit():
    cases=overlap=lower=0
    for h,poly in [(2,0b111),(3,0b1011),(4,0b10011)]:
        q=1<<h
        for a in range(1,q):assert any(mul(a,b,h,poly)==1 for b in range(1,q))
        for t in range(3,min(q,8)+1):
            for k in range(1,min(3,t-1)+1):
                n=min(k*h,8); X=range(1<<n); k=(n+h-1)//h
                for u in X:
                    vals=[evaluate(u,h,k,a,poly) for a in range(t)]
                    for v in range(q):
                        if u or v: assert vals.count(v)<=max(k,2);overlap+=1
                A=[0]+[1<<i for i in range(t-1)]
                for d in range(1,1<<(t-1)):
                    assert sum((a^d) in A for a in A)<=2;overlap+=1
                seen={};witness=None
                for x in X:
                    F=[v for _,v in fiber(x,h,k,t,poly)];key=tuple(F[i]^F[0] for i in range(1,k))
                    if key in seen:witness=(seen[key],x);break
                    seen[key]=x
                assert witness is not None
                x,y=witness;f=dict(fiber(x,h,k,t,poly));g=dict(fiber(y,h,k,t,poly));v=f[0]^g[0]
                assert sum(f[a]^v==g[a] for a in A)>=k;lower+=1
                tags={a|(mul(mul(a,a,h,poly),a,h,poly)<<h) for a in range(t)}
                for d in range(1,q*q):assert sum((a^d) in tags for a in tags)<=2;overlap+=1
                cases+=1
    return cases,overlap,lower

class Circuit:
    def __init__(self,n,t):
        self.n=n;self.tags=list(range(n+1,n+t));self.size=n+t-1;self.gates=[];self.F=[(-a,-b) for i,a in enumerate(self.tags) for b in self.tags[i+1:]]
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
    def run(self,x,tag):
        val=[0]+[(x>>i)&1 for i in range(self.n)]+[int(tag==j) for j in range(1,len(self.tags)+1)]
        for op,a,b,z in self.gates:
            assert len(val)==z
            val.append({'and':val[a]&val[b],'xor':val[a]^val[b],'or':val[a]|val[b],'zero':0}[op])
        return tuple(val[1:])

def build(h,k,t,poly):
    n=h*k;C=Circuit(n,t); outputs=[]
    for tag,a in enumerate(C.tags,1):
        masked=[C.gate('and',a,j+1) for j in range(n)]
        outputs.append([C.reduce('xor',[masked[i] for i in range(n) if (evaluate(1<<i,h,k,tag,poly)>>b)&1]) for b in range(h)])
    payload=[C.reduce('or',[r[b] for r in outputs]) for b in range(h)]
    return C,payload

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

def circuit_audit():
    runs=ret=unique=0
    for h,k,t,poly in [(2,1,3,7),(2,2,4,7),(3,2,5,11),(3,3,7,11)]:
        C,payload=build(h,k,t,poly)
        for x in range(1<<C.n):
            for tag in range(t):
                v=C.run(x,tag);assert sat(C.F,v)
                p=sum(v[j-1]<<b for b,j in enumerate(payload));assert p==evaluate(x,h,k,tag,poly)
                seed={j:v[j-1] for j in range(1,C.n+t)};u=unit(C.F,C.size,seed)
                assert u is not None and len(u)==C.size and all(u[j]==v[j-1] for j in u);unique+=1
                if tag==0:
                    assert all(not bit for bit in v[C.n:]);ret+=1
                    assert all(any(abs(l)>C.n and l<0 for l in c) for c in C.F)
                runs+=1
    return runs,ret,unique

if __name__=='__main__':
    print('field_cases, overlap_checks, pigeonhole_witnesses:',field_audit())
    print('emitted_cnf_assignments, zero_retractions, unique_UP_extensions:',circuit_audit())
