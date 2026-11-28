"""Explicit shared arithmetic circuit compiler and independent structural audit.
No polynomial monomial expansion is used in the compiler. Field F3.
"""
from itertools import product
from random import Random
from pathlib import Path
import json

def support(G):
    V=[]
    for op,*v in G:
        V.append({v[0]} if op=='var' else set() if op=='const' else V[v[0]]|V[v[1]])
    return V

def evaluate(G,x):
    vals=[]
    for op,*v in G:
        if op=='var': a=int(x[v[0]]==v[1])
        elif op=='const': a=v[0]
        else:
            u,w=(vals[i] for i in v)
            a=u+w if op=='add' else u-w if op=='sub' else u*w
        vals.append(a%3)
    return vals

def domains(G,d):
    V=support(G);D=[set() for _ in G];D[-1].add(frozenset());S=T=h=extra=0
    for g in reversed(range(len(G))):
        op,*v=G[g]
        for A in D[g]:
            S+=(d+1)**len(A)
            E=A|(V[v[0]]&V[v[1]]) if op=='mul' else A
            h=max(h,len(E))
            if op=='mul':
                T+=(d+1)**len(E)
                extra+=(d+1)**len(E)*(len(E-A)+2)
            elif op in ('add','sub'):extra+=(d+1)**len(A)
            if op not in ('var','const'):
                for u in v:D[u].add(frozenset(E&V[u]))
    return S,T,h,extra

def compile(G,k,d):
    V=support(G);H=[];W=[];cache={};T=0
    def emit(op,*v):
        s={v[0]} if op=='var' else set() if op=='const' else W[v[0]]|W[v[1]]
        if op=='mul':assert W[v[0]].isdisjoint(W[v[1]])
        H.append((op,*v));W.append(s);return len(H)-1
    const=[emit('const',a) for a in range(3)]
    var={(i,j):emit('var',i,j) for i in range(k) for j in range(1,d+1)}
    basis=var.copy()
    for i in range(k):
        z=const[1]
        for j in range(1,d+1):z=emit('sub',z,var[i,j])
        basis[i,0]=z
    def rec(g,c):
        nonlocal T
        c={i:a for i,a in c.items() if i in V[g]};key=g,tuple(sorted(c.items()))
        if key in cache:return cache[key]
        op,*v=G[g]
        if op=='const':z=const[v[0]%3]
        elif op=='var':
            i,j=v;z=const[int(c[i]==j)] if i in c else var[i,j]
        elif op!='mul':z=emit(op,rec(v[0],c),rec(v[1],c))
        else:
            u,w=v;J=sorted((V[u]&V[w])-c.keys());z=const[0]
            for b in product(range(d+1),repeat=len(J)):
                T+=1;C=c|dict(zip(J,b))
                t=emit('mul',rec(u,C),rec(w,C))
                for i,a in zip(J,b):t=emit('mul',t,basis[i,a])
                z=emit('add',z,t)
        assert W[z]<=V[g]-c.keys();cache[key]=z;return z
    out=rec(len(G)-1,{})
    return H,out,len(cache),T

def nested(k):
    G=[('var',k,1)]
    for i in reversed(range(k)):
        g=len(G)-1;G.append(('var',i,1));x=len(G)-1;G.append(('add',x,g));G.append(('mul',len(G)-1,x))
    return G

def main():
    r=Random(233);assignments=instances=gates=products=0;examples=[]
    for it in range(310):
        if it<300:
            k=r.randrange(1,6);d=r.randrange(1,4)
            G=[('var',i,j) for i in range(k) for j in range(1,d+1)]+[('const',r.randrange(3))]
            for _ in range(r.randrange(2,20)):
                G.append((r.choice(('add','sub','mul')),r.randrange(len(G)),r.randrange(len(G))))
            xs=product(range(d+1),repeat=k)
        else:
            depth=(it-299)*5;k=depth+1;d=1;G=nested(depth)
            xs=[tuple(r.randrange(2) for _ in range(k)) for _ in range(100)]
        H,out,S,T=compile(G,k,d);s,t,h,extra=domains(G,d)
        assert (S,T)==(s,t)
        bound=2*k*d+3+S+(h+2)*T
        assert len(H)==2*k*d+3+extra
        assert len(H)<=bound
        for x in xs:
            assert evaluate(G,x)[-1]==evaluate(H,x)[out];assignments+=1
        instances+=1;gates+=len(H);products+=sum(op=='mul' for op,*_ in H)
        if it>=300:examples.append(dict(depth=depth,input_gates=len(G),compiled_gates=len(H),states=S,transitions=T,h_live=h,bound=bound))
    res=dict(instances=instances,assignment_checks=assignments,compiled_gates_checked=gates,disjoint_product_gates=products,resource_bound_checks=instances,exact_gate_count_checks=instances,nested_examples=examples,status='pass')
    print(json.dumps(res,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(res,indent=2)+'\n')
if __name__=='__main__':main()
