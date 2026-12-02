"""Independent sparse polynomial audit of R194 and live-context pruning.
Arithmetic over F3, one-hot block states 0,...,d. Polynomial monomials
are tuples of (block,coordinate); multiply rejects overlapping blocks.
"""
from itertools import product
from random import Random
import json
from pathlib import Path

def add(a,b):
    z=a.copy()
    for m,c in b.items():
        z[m]=(z.get(m,0)+c)%3
        if not z[m]:del z[m]
    return z

def scale(a,c):return {m:v*c%3 for m,v in a.items() if v*c%3}
def mul(a,b):
    z={}
    for m,c in a.items():
        for n,e in b.items():
            assert not ({i for i,j in m}&{i for i,j in n}), (m,n)
            z=add(z,{tuple(sorted(m+n)):c*e%3})
    return {m:c for m,c in z.items() if c}

def basis(i,a,d):
    return {((i,a),):1} if a else {():1,**{((i,j),):2 for j in range(1,d+1)}}

def evaluate(p,x):return sum(c for m,c in p.items() if all(x[i]==j for i,j in m))%3

def supports(G):
    V=[]
    for op,*v in G:
        V.append({v[0]} if op=='var' else set() if op=='const' else V[v[0]]|V[v[1]])
    return V

def direct(G,x):
    vals=[]
    for op,*v in G:
        if op=='var':z=int(x[v[0]]==v[1])
        elif op=='const':z=v[0]
        else:
            a,b=(vals[i] for i in v);z=a+b if op=='add' else a-b if op=='sub' else a*b
        vals.append(z%3)
    return vals[-1]

def compile(G,d,trim):
    V=supports(G);cache={};transitions=0;peak=0
    def rec(g,c):
        nonlocal transitions,peak
        if trim:c={i:a for i,a in c.items() if i in V[g]}
        key=g,tuple(sorted(c.items()))
        if key in cache:return cache[key]
        peak=max(peak,len(c));op,*v=G[g]
        if op=='var':
            i,j=v;z=({():1} if c[i]==j else {}) if i in c else {((i,j),):1}
        elif op=='const':z={():v[0]} if v[0] else {}
        elif op in ('add','sub'):
            z=add(rec(v[0],c),scale(rec(v[1],c),1 if op=='add' else 2))
        else:
            u,w=v;J=sorted((V[u]&V[w])-c.keys());z={}
            for b in product(range(d+1),repeat=len(J)):
                C=c|dict(zip(J,b));transitions+=1;peak=max(peak,len(C))
                t=mul(rec(u,C),rec(w,C))
                for i,a in zip(J,b):t=mul(t,basis(i,a,d))
                z=add(z,t)
        assert all(len({i for i,j in m})==len(m) and {i for i,j in m}<=V[g]-c.keys() for m in z)
        cache[key]=z;return z
    result=rec(len(G)-1,{})
    return result,len(cache),transitions,peak

def predicted(G,d,trim):
    V=supports(G);D=[set() for _ in G];D[-1].add(frozenset());slots=0;states=0
    for g in reversed(range(len(G))):
        op,*v=G[g]
        for A in D[g]:
            states+=(d+1)**len(A)
            if op in ('var','const'):continue
            E=A|(V[v[0]]&V[v[1]]) if op=='mul' else A
            if op=='mul':slots+=(d+1)**len(E)
            for u in v:D[u].add(frozenset(E&V[u] if trim else E))
    return states,slots

def nested(k):
    G=[('var',k,1)]
    for i in reversed(range(k)):
        g=len(G)-1;G.append(('var',i,1));x=len(G)-1;G.append(('add',x,g));G.append(('mul',len(G)-1,x))
    return G

def main():
    r=Random(232);instances=assignments=improvements=0
    for _ in range(250):
        k=r.randrange(1,5);d=r.randrange(1,3)
        G=[('var',i,j) for i in range(k) for j in range(1,d+1)]+[('const',r.randrange(3))]
        for _ in range(r.randrange(2,15)):
            G.append((r.choice(('add','sub','mul')),r.randrange(len(G)),r.randrange(len(G))))
        old=compile(G,d,False);new=compile(G,d,True)
        assert old[0]==new[0] and new[1]<=old[1] and new[2]<=old[2]
        assert old[1:3]==predicted(G,d,False) and new[1:3]==predicted(G,d,True)
        improvements+=new[1]<old[1]
        for x in product(range(d+1),repeat=k):
            assert evaluate(new[0],x)==direct(G,x);assignments+=1
        instances+=1
    examples=[]
    for k in range(1,11):
        G=nested(k);old=compile(G,1,False);new=compile(G,1,True)
        assert old[0]==new[0] and new[3]==1 and old[3]==k
        assert old[1:3]==predicted(G,1,False) and new[1:3]==predicted(G,1,True)
        examples.append(dict(k=k,original_states=old[1],trimmed_states=new[1],original_transitions=old[2],trimmed_transitions=new[2],original_peak=old[3],trimmed_peak=new[3]))
    out=dict(random_dags=instances,assignment_checks=assignments,state_reduction_instances=improvements,exact_resource_count_checks=2*(instances+len(examples)),nested_examples=examples,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
