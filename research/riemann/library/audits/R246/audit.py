"""Independent actual topological DAG emitters and domain accounting over Z/qZ."""
from itertools import product
from random import Random
from collections import defaultdict
import json
from pathlib import Path

def support(G):
    V=[]
    for op,*v in G: V.append({v[0]} if op=='var' else set() if op=='const' else V[v[0]]|V[v[1]])
    return V

def evaluate(G,x,q):
    out=[]
    for op,*v in G:
        if op=='var': a=int(x[v[0]]==v[1])
        elif op=='const': a=v[0]
        else:
            u,w=(out[i] for i in v);a=u+w if op=='add' else u-w if op=='sub' else u*w
        out.append(a%q)
    return out

def domains(G,d):
    V=support(G);D=[set() for _ in G];D[-1].add(frozenset());Q=d+1
    S=T=h=old=term=part=add=0; C=[set() for _ in G]
    for g in reversed(range(len(G))):
        op,*v=G[g]
        for A in D[g]:
            S+=Q**len(A); E=A|(V[v[0]]&V[v[1]]) if op=='mul' else A
            h=max(h,len(E))
            if op=='mul':
                T+=Q**len(E);old+=Q**len(E)*(len(E-A)+2)
                B=A
                C[g].add(B)
                for i in sorted(E-A): B=B|{i};C[g].add(B)
            elif op in ('add','sub'):add+=Q**len(A);old+=Q**len(A)
            if op not in ('var','const'):
                for u in v:D[u].add(frozenset(E&V[u]))
        if op=='mul':
            O=V[v[0]]&V[v[1]]
            for B in C[g]:
                if O<=B:term+=Q**len(B)
                else:part+=Q**len(B)
    return S,T,h,old,term,part,add,D,C

def compile(G,k,d,q,factored):
    V=support(G);H=[];W=[];cache={};calls=set();Q=d+1;terminal=partial=branches=adds=0
    def emit(op,*v):
        s={v[0]} if op=='var' else set() if op=='const' else W[v[0]]|W[v[1]]
        if op=='mul':assert W[v[0]].isdisjoint(W[v[1]])
        H.append((op,*v));W.append(s);return len(H)-1
    const=[emit('const',a) for a in range(q)]
    var={(i,j):emit('var',i,j) for i in range(k) for j in range(1,Q)}
    basis=var.copy()
    for i in range(k):
        z=const[1]
        for j in range(1,Q):z=emit('sub',z,var[i,j])
        basis[i,0]=z
    def rec(g,c,internal=False):
        nonlocal terminal,partial,branches,adds
        c={i:a for i,a in c.items() if i in V[g]};key=g,tuple(sorted(c.items()))
        if not internal:calls.add(key)
        if key in cache:return cache[key]
        op,*v=G[g]
        if op=='const':z=const[v[0]%q]
        elif op=='var':
            i,j=v;z=const[int(c[i]==j)] if i in c else var[i,j]
        elif op!='mul':adds+=1;z=emit(op,rec(v[0],c),rec(v[1],c))
        else:
            u,w=v;J=sorted((V[u]&V[w])-c.keys())
            if factored:
                if not J:
                    terminal+=1;z=emit('mul',rec(u,c),rec(w,c))
                else:
                    partial+=1;i=J[0];z=None
                    for a in range(Q):
                        t=emit('mul',basis[i,a],rec(g,c|{i:a},True))
                        z=t if z is None else emit('add',z,t)
            else:
                z=const[0]
                for b in product(range(Q),repeat=len(J)):
                    branches+=1;C=c|dict(zip(J,b));t=emit('mul',rec(u,C),rec(w,C))
                    for i,a in zip(J,b):t=emit('mul',t,basis[i,a])
                    z=emit('add',z,t)
        assert W[z]<=V[g]-c.keys();cache[key]=z;return z
    out=rec(len(G)-1,{})
    return H,out,cache,calls,terminal,partial,branches,adds

def nested(k):
    G=[('var',k,1)]
    for i in reversed(range(k)):
        g=len(G)-1;G.append(('var',i,1));x=len(G)-1;G.append(('add',x,g));G.append(('mul',len(G)-1,x))
    return G

def overlap(k):
    G=[('var',i,1) for i in range(k)]
    g=0
    for i in range(1,k):G.append(('add',g,i));g=len(G)-1
    G.append(('mul',g,g));return G

def run():
    rng=Random(246);n=checks=oldg=newg=mul=domainchecks=0;examples=[];strict=0;regress=0
    cases=[]
    for _ in range(400):
        k=rng.randrange(1,6);d=rng.randrange(1,4);q=rng.choice((2,3,5,6,7));G=[('var',i,j) for i in range(k) for j in range(1,d+1)]+[('const',rng.randrange(q))]
        for _ in range(rng.randrange(2,22)):G.append((rng.choice(('add','sub','mul')),rng.randrange(len(G)),rng.randrange(len(G))))
        cases.append(('random',G,k,d,q,None))
    for k in range(1,10):cases.append(('wide',overlap(k),k,1,3,None))
    for k in (5,10,20,40):cases.append(('nested',nested(k),k+1,1,3,100))
    for name,G,k,d,q,sample in cases:
        Q=d+1;S,T,h,old,P,L,A,D,C=domains(G,d)
        H,z,cache,calls,p,l,t,a=compile(G,k,d,q,True)
        J,y,oldcache,oldcalls,_,_,oldt,olda=compile(G,k,d,q,False)
        pre=2*k*d+q
        assert (len(oldcache),oldt,olda)==(S,T,A)
        assert len(J)==pre+old
        assert len(calls)==len(oldcalls)==S and calls==oldcalls
        assert (p,l,a)==(P,L,A)
        assert len(H)==pre+A+P+(2*Q-1)*L
        assert P<=T and (Q-1)*L<=T
        assert (Q-1)*(len(H)-pre-A)<=(3*Q-2)*T
        # Domain count not just aggregate: compare exact keys with full Cartesian products.
        expected={(g,tuple(zip(sorted(B),b))) for g,ds in enumerate(D) for B in ds for b in product(range(Q),repeat=len(B))}
        assert calls==expected
        ex2={(g,tuple(zip(sorted(B),b))) for g,ds in enumerate(C) for B in ds for b in product(range(Q),repeat=len(B))}
        assert set(cache)==expected|ex2
        # Per-request tensor upper bound <= original flat emitter cost.
        assert len(H)<=len(J)
        xs=product(range(Q),repeat=k) if sample is None else (tuple(rng.randrange(Q) for _ in range(k)) for _ in range(sample))
        for x in xs:
            target=evaluate(G,x,q)[-1];assert evaluate(H,x,q)[z]==evaluate(J,x,q)[y]==target;checks+=1
        n+=1;domainchecks+=2;oldg+=len(J);newg+=len(H);mul+=sum(op=='mul' for op,*_ in H);strict+=len(H)<len(J);regress+=len(H)>len(J)
        if name!='random':examples.append(dict(kind=name,k=k,old=len(J),new=len(H),S=S,T=T,terminal=P,partial=L,h=h))
    res=dict(instances=n,assignment_checks=checks,exact_domain_set_checks=domainchecks,old_vertices=oldg,new_vertices=newg,disjoint_products=mul,strict_improvements=strict,regressions=regress,examples=examples)
    print(json.dumps(res,indent=2));Path(__file__).with_name('results.json').write_text(json.dumps(res,indent=2)+'\n')
if __name__=='__main__':run()
