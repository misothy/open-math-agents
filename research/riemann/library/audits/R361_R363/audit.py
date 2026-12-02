#!/usr/bin/env python3
import itertools as it, random, json
from collections import Counter
from math import comb
import networkx as nx
S=Counter()
def par(x):return x.bit_count()%2
def rank(rows):
    p={}
    for r in rows:
        while r:
            j=r.bit_length()-1
            if j in p:r^=p[j]
            else:p[j]=r;break
    return len(p)
def linear(n,A,b):
    hit=Counter();sat=0
    for x in range(1<<n):
        bad=[i for i,a in enumerate(A) if par(x&a)!=b[i]]
        sat+=not bad
        if len(bad)==1:
            i=bad[0];hit[i,x&A[i]]+=1
        S['linear_assignments']+=1
    if sat:return
    S['inconsistent_systems']+=1
    for i,a in enumerate(A):
        B=A[:i]+A[i+1:];c=b[:i]+b[i+1:];r=rank(B)
        ok=rank([v|(w<<n) for v,w in zip(B,c)])==r
        ro=rank([v&~a for v in B]);s=a.bit_count()
        found=[v for (j,p),v in hit.items() if j==i]
        assert len(found)==(2**(s-r+ro) if ok else 0)
        assert all(v==2**(n-s-ro) for v in found)
        S['linear_row_checks']+=1;S['linear_critical_clauses']+=len(found)
def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    while len(c)>1 and c[-1]==0:c.pop()
    return c
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    while len(c)>1 and c[-1]==0:c.pop()
    return c
def tree(G,W,add,mul,zero,one):
    blocks=list(nx.biconnected_components(G));n=len(G);m=G.number_of_edges()
    adj=[[] for _ in range(n+len(blocks))]
    for i,B in enumerate(blocks,n):
        for v in B:adj[i].append(v);adj[v].append(i)
    parent={0:-1};order=[0]
    for v in order:
        for u in adj[v]:
            if u==parent[v]:continue
            assert u not in parent
            parent[u]=v;order.append(u)
    assert len(order)==len(adj)
    msg={}
    for v in reversed(order):
        a,b=one,zero
        for u in adj[v]:
            if u==parent[v]:continue
            c,d=msg[u]
            if v<n:a,b=mul(a,c),add(mul(b,add(c,d)),mul(a,d))
            else:a,b=add(mul(a,c),mul(b,d)),add(mul(a,d),mul(b,c))
        if v<n:msg[v]=(add(mul(a,W[v]),b),add(a,b))
        else:msg[v]=(a,b) if (len(adj[v])-1)%2==0 else (b,a)
    return msg[0][0],1<<(m-n+1)
def graph(G,ch,rng):
    n=len(G);E=list(G.edges());m=len(E);assert nx.is_connected(G) and par(ch)
    inc=[sum(1<<i for i,e in enumerate(E) if v in e) for v in range(n)]
    local=[]
    for v in range(n):
        H=G.copy();H.remove_node(v);comp=[]
        for C in nx.connected_components(H):
            mask=sum(1<<i for i,(u,w) in enumerate(E) if (u==v and w in C) or (w==v and u in C))
            comp.append((mask,par(ch&sum(1<<u for u in C))));assert mask
        local.append(comp)
    clauses=[]
    for v in range(n):
        p=inc[v]
        while True:
            if par(p)!=((ch>>v)&1):clauses.append((v,p))
            if not p:break
            p=(p-1)&inc[v]
    crit={(v,p) for v,p in clauses if all(par(p&a)==b for a,b in local[v])}
    single=Counter();hist=Counter();weighted=deleted=one_core=0
    W=[rng.randrange(5) for v in range(n)];allow={v for v in range(n) if rng.randrange(2)}
    for x in range(1<<m):
        bad=[(v,x&inc[v]) for v in range(n) if par(x&inc[v])!=((ch>>v)&1)]
        assert len(bad)%2==1
        if len(bad)==1:single[bad[0]]+=1
        core=[v for v,p in bad if (v,p) in crit];assert core
        if len(core)==1:assert len(bad)==1;one_core+=1
        hist[len(core)]+=1;prod=1
        for v in core:prod*=W[v]
        weighted+=prod;deleted+=set(core)<=allow;S['graph_assignments']+=1
    assert set(single)==crit
    for v in range(n):
        d=inc[v].bit_count();c=len(local[v])
        assert sum(u==v for u,p in crit)==2**(d-c)
        assert all(single[u,p]==2**(m-d-n+1+c) for u,p in crit if u==v)
        S['vertex_formula_checks']+=1
    assert one_core==n*2**(m-n+1)
    p,f=tree(G,[[0,1]]*n,add,mul,[0],[1]);assert [a*f for a in p]==[hist[i] for i in range(max(hist)+1)]
    a,f=tree(G,W,int.__add__,int.__mul__,0,1);assert a*f==weighted
    a,f=tree(G,[int(v in allow) for v in range(n)],int.__add__,int.__mul__,0,1);assert a*f==deleted
    S.update(graph_cases=1,original_clauses=len(clauses),critical_clauses=len(crit),polynomial_coefficients=len(p),weighted_checks=1,vertex_deletion_checks=1,strict_core_reductions=int(len(crit)<len(clauses)))
    if n<=3:
        masks=[sum(1<<i for i,(v,p) in enumerate(clauses) if x&inc[v]==p) for x in range(1<<m)]
        cm=sum(1<<i for i,c in enumerate(clauses) if c in crit)
        for sub in range(1<<len(clauses)):
            assert all(sub&x for x in masks)==(sub&cm==cm);S['subformula_checks']+=1
def main():
    rng=random.Random(361363)
    for n in range(4):
        for m in range(4):
            for rows in it.product(range(1<<n),repeat=m):
                for b in it.product(range(2),repeat=m):linear(n,list(rows),list(b))
    for _ in range(400):
        n=rng.randrange(1,9);m=rng.randrange(1,11)
        linear(n,[rng.randrange(1<<n) for _ in range(m)],[rng.randrange(2) for _ in range(m)])
    for n in range(1,6):
        E=list(it.combinations(range(n),2))
        for mask in range(1<<len(E)):
            G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(e for i,e in enumerate(E) if mask>>i&1)
            if not nx.is_connected(G):continue
            ch=[x for x in range(1<<n) if par(x)]
            for c in ch if n<=4 else rng.sample(ch,2):graph(G,c,rng)
    for n in range(6,10):
        for _ in range(20):
            G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from((i,rng.randrange(i)) for i in range(1,n))
            missing=list(nx.non_edges(G));G.add_edges_from(rng.sample(missing,min(len(missing),rng.randrange(4))))
            ch=rng.randrange(1<<n);ch^=int(not par(ch));graph(G,ch,rng)
    for n in [2,10,50,200]:
        G=nx.star_graph(n-1);p,f=tree(G,[[0,1]]*n,add,mul,[0],[1]);assert f==1
        assert p==[0]+[comb(n-1,j)+(j==1) for j in range(1,n)];S['large_star_checks']+=1
    # A row-minimal binary contradiction need not have an unsatisfiable critical-clause core.
    A=[3,5,7,10,11];b=[1,0,0,0,0]
    assert rank(A)==4 and all(rank(A[:i]+A[i+1:])==4 for i in range(5))
    bad=[{(i,x&a) for i,a in enumerate(A) if par(x&a)!=b[i]} for x in range(16)]
    assert all(bad)
    critical=set.union(set(),*(h for h in bad if len(h)==1))
    assert len(critical)==5 and not bad[3]&critical
    S['nongraph_negative_controls']+=1
    print(json.dumps(dict(sorted(S.items())),sort_keys=True))
if __name__=='__main__':main()
