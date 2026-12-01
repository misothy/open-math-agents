#!/usr/bin/env python3
"""Linear clausewise backdoors: exact original-model and subspace oracles."""
import itertools as it, random, json, collections
R=random.Random(346348); S=collections.Counter()
def par(x): return x.bit_count()&1
def basis_add(B,v):
    for b in B: v=min(v,v^b)
    if not v:return B
    return tuple(sorted([min(b,b^v) for b in B]+[v],reverse=True))
def basis(vs):
    B=()
    for v in vs:B=basis_add(B,v)
    return B
def span(B):
    t={0}
    for b in B:t|={x^b for x in t}
    return t
def inside(B,v):return basis_add(B,v)==B
def parity_affine(n,eq):
    # Reduced echelon with RHS bit separately, produce x_i = c_i xor dot(v_i,t)
    piv={}
    for a,b in eq:
        for p,(u,v) in sorted(piv.items(),reverse=True):
            if a>>p&1:a^=u;b^=v
        if not a:
            if b:return None
            continue
        p=a.bit_length()-1
        for k,(u,v) in list(piv.items()):
            if u>>p&1:piv[k]=(u^a,v^b)
        piv[p]=(a,b)
    free=[j for j in range(n) if j not in piv]; f={j:1<<i for i,j in enumerate(free)}
    forms=[]
    for i in range(n):
        if i in f:forms.append((f[i],0))
        else:
            a,b=piv[i]; forms.append((sum(f[j] for j in free if a>>j&1),b))
    return len(free),forms
# literals (variable, bit that makes literal true), clauses have 0,1,2 literals
# return plane list + affine equations from rank <=1 clauses; keep original forms for count
# rank=2 clauses can always be made affine on a hit coset

def plane_catalog(forms,clauses):
    planes=set()
    for cl in clauses:
        B=basis(forms[i][0] for i,b in cl)
        if len(B)==2:planes.add(tuple(sorted(span(B)-{0})))
    return sorted(planes)
def hit(B,P):return any(inside(B,v) for v in P)
def find(planes,k,B=()):
    S['search_nodes']+=1
    p=next((p for p in planes if not hit(B,p)),None)
    if p is None:return B
    if k==0:return None
    for v in p:
        out=find(planes,k-1,basis_add(B,v))
        if out is not None:return out
    return None
def optimal(planes):
    for k in range(len(planes)+1):
        B=find(planes,k)
        if B is not None:return B
    raise AssertionError

def approx(planes):
    W=(); packing=[]
    for p in planes:
        if not hit(W,p):packing.append(p);W=basis((*W,*p))
    assert all(hit(W,p) for p in planes)
    assert len(W)==2*len(packing)
    return W,packing

def count(d,forms,clauses,B):
    ans=0; witness=None
    for vals in range(1<<len(B)):
        S['count_branches']+=1
        aff=parity_affine(d,[(b,vals>>i&1) for i,b in enumerate(B)]);assert aff is not None
        e,sub=aff
        cf=[]
        for v,c in forms:
            vv=0;cc=c
            for i,(w,b) in enumerate(sub):
                if v>>i&1:vv^=w;cc^=b
            cf.append((vv,cc))
        eq=[];bad=False
        for cl in clauses:
            C=basis(cf[i][0] for i,b in cl);assert len(C)<=1
            if not C:
                if not any(cf[i][1]==b for i,b in cl):bad=True;break
            else:
                a=C[0];ok=[t for t in (0,1) if any((cf[i][1]^(t if cf[i][0] else 0))==b for i,b in cl)]
                if not ok:bad=True;break
                if len(ok)==1:eq.append((a,ok[0]))
        if bad:continue
        res=parity_affine(e,eq)
        if res is None:continue
        dim,ff=res;ans+=1<<dim
        if witness is None:
            p=sum(c<<i for i,(a,c) in enumerate(ff));t=sum((par(a&p)^c)<<i for i,(a,c) in enumerate(sub));witness=sum((par(a&t)^c)<<i for i,(a,c) in enumerate(forms))
    return ans,witness

def valid(x,eq,clauses):return all(par(a&x)==b for a,b in eq) and all(any(x>>i&1==b for i,b in cl) for cl in clauses)

def all_spaces(d):
    spaces={()};front={()}
    while front:
        nxt={basis_add(b,v) for b in front for v in range(1,1<<d)}-spaces
        spaces|=nxt;front=nxt
    return sorted(spaces,key=lambda b:(len(b),b))
SP={d:all_spaces(d) for d in range(6)}
# independently test minimal hitting and per-coset semantic affineness by enumeration

def check(n,eq,clauses):
    S['instances']+=1
    xs=[x for x in range(1<<n) if valid(x,eq,clauses)];S['original_assignments']+=1<<n
    aff=parity_affine(n,eq)
    if aff is None:assert not xs;S['inconsistent_xor']+=1;return
    d,forms=aff
    actual={x for x in range(1<<n) if all(par(x&a)==b for a,b in eq)}
    image={sum((par(a&t)^c)<<i for i,(a,c) in enumerate(forms)) for t in range(1<<d)}
    assert image==actual;S['affine_bijections']+=1
    planes=plane_catalog(forms,clauses);B=optimal(planes);W,packing=approx(planes)
    assert len(packing)<=len(B)<=len(W)<=2*len(B)
    S['packing_bounds']+=1
    for V in [B,W]:
        v,w=count(d,forms,clauses,V);assert v==len(xs);assert (w is None)==(not xs)
        if w is not None:assert valid(w,eq,clauses)
        S['count_comparisons']+=1
    if d<=5:
        # independent membership test uses explicit spans, no recursive search
        ref=next(V for V in SP[d] if all(set(p)&span(V) for p in planes));assert len(ref)==len(B);S['minimum_checks']+=1
    if d<=4:
        for V in SP[d]:
            cond=all(set(p)&span(V) for p in planes);cells=collections.defaultdict(list)
            for t in range(1<<d):cells[sum(par(v&t)<<j for j,v in enumerate(V))].append(t)
            semantic=True
            for cell in cells.values():
                for cl in clauses:
                    good=[t for t in cell if any(par(forms[i][0]&t)^forms[i][1]==b for i,b in cl)]
                    if good:
                        D={t^good[0] for t in good};semantic &= all(a^b in D for a in D for b in D)
                    S['coset_clause_checks']+=1
            assert semantic==cond;S['subspace_semantic_checks']+=1
    S['max_dimension']=max(S['max_dimension'],d)

def reduce_scc(n,F,x0):
    F0=[tuple((i,b^(x0>>i&1)) for i,b in c) for c in F]
    adj=[{i} for i in range(n)]; forbidden=[]
    for c in F0:
        assert any(b==0 for i,b in c)
        neg={i for i,b in c if b==0};positive={i for i,b in c if b==1}
        if positive:
            assert len(neg)==len(positive)==1
            adj[next(iter(neg))].add(next(iter(positive)))
        else:forbidden.append(neg)
    reach=[]
    for i in range(n):
        q=[i];v={i}
        while q:
            a=q.pop()
            for b in adj[a]-v:v.add(b);q.append(b)
        reach.append(frozenset(v))
    def viable(c):return not any(f<=c for f in forbidden)
    C=sorted({c for c in reach if viable(c)},key=lambda c:tuple(sorted(c)))
    lookup={c:i for i,c in enumerate(C)};idx=[lookup.get(c,-1) for c in reach]
    H={(i,j) for i,j in it.combinations(range(len(C)),2) if C[i]<=C[j] or C[j]<=C[i] or not viable(C[i]|C[j])}
    F2=[]
    for c in F0:
        if any(idx[i]<0 and b==0 for i,b in c):continue
        c=set((idx[i],b) for i,b in c if idx[i]>=0)
        if any((i,b^1) in c for i,b in c):continue
        assert c
        F2.append(tuple(sorted(c)))
    E={tuple(sorted({i for i,b in c})) for c in F2 if len({i for i,b in c})==2}
    assert E<=H
    return C,idx,F2,E,H

def cover(E,k,C=frozenset()):
    e=next((e for e in E if C.isdisjoint(e)),None)
    if e is None:return C
    if not k:return None
    for v in e:
        r=cover(E,k-1,C|{v})
        if r is not None:return r
    return None

def mincover(E,n):return next(r for k in range(n+1) if (r:=cover(E,k)) is not None)

def scc_checks():
    for _ in range(500):
        n=R.randrange(1,9);F=[tuple((R.randrange(n),R.randrange(2)) for _ in range(R.randrange(1,3))) for _ in range(R.randrange(0,12))];models={x for x in range(1<<n) if valid(x,[],F)}
        if not models:continue
        x0=min(models);C,idx,F2,E,H=reduce_scc(n,F,x0);N=len(C)
        lift=lambda z:x0^sum(((z>>j&1) if j>=0 else 0)<<i for i,j in enumerate(idx))
        assert {lift(z) for z in range(1<<N) if valid(z,[],F2)}==models
        norm={x^x0 for x in models};assert (not H)==all(x^y in norm for x in norm for y in norm);S['scc_affine_checks']+=1
        K=mincover(E,N);S['reduced_cover_checks']+=1
        for _ in range(3):
            eq=[(R.randrange(1<<n),R.randrange(2)) for _ in range(R.randrange(0,n+1))];eq2=[]
            for a,b in eq:
                c=0
                for i,j in enumerate(idx):
                    if a>>i&1 and j>=0:c^=1<<j
                eq2.append((c,b^par(a&x0)))
            ref=sum(valid(x,eq,F) for x in models);aff=parity_affine(N,eq2)
            if aff is None:assert ref==0
            else:
                d,forms=aff;B=basis(forms[i][0] for i in K);v,w=count(d,forms,F2,B);assert v==ref
                if w is not None:assert valid(lift(w),eq,F)
            S['scc_cover_counts']+=1
    # exact equality with vertex cover in independent coordinates
    for n in range(1,6):
        edges=list(it.combinations(range(n),2))
        masks=range(1<<len(edges)) if n<=4 else [R.randrange(1<<len(edges)) for _ in range(200)]
        for mask in masks:
            E=[e for i,e in enumerate(edges) if mask>>i&1];ps=[(1<<i,1<<j,(1<<i)^(1<<j)) for i,j in E];assert len(optimal(ps))==len(mincover(E,n));S['coordinate_graph_optima']+=1
    # strict gap between the reduced clause graph and closure conflict graph
    for N in [2,8,32,128]:
        n=2*N+2;F=[((i,0),(2*N+i//N,1)) for i in range(2*N)]+[((2*N,0),(2*N+1,0))]
        C,idx,F2,E,H=reduce_scc(n,F,0);K={idx[2*N],idx[2*N+1]};assert all(not K.isdisjoint(e) for e in E)
        assert all(tuple(sorted((idx[i],idx[j]))) in H for i in range(N) for j in range(N,2*N))
        d,forms=parity_affine(len(C),[]);v,w=count(d,forms,F2,basis(forms[i][0] for i in K));assert v==1+(1<<(N+1));S['large_scc_gap_cases']+=1

def run():
    # All choices of four possible clauses on 2 vars, each of 16 one-row XOR systems
    cls=[((0,a),(1,b)) for a,b in it.product(range(2),repeat=2)]
    for mask in range(16):
        for a,b in it.product(range(4),range(2)):check(2,[(a,b)],[c for i,c in enumerate(cls) if mask>>i&1])
    for _ in range(480):
        n=R.randrange(1,9);eq=[(R.randrange(1<<n),R.randrange(2)) for _ in range(R.randrange(n+2))];clauses=[tuple((R.randrange(n),R.randrange(2)) for j in range(R.choice([0,1,2,2,2,2]))) for _ in range(R.randrange(1,9))];check(n,eq,clauses)
    # all triples of planes in dimension 4 and randomized dimension 5
    for d in [3,4,5]:
        planes=sorted({tuple(sorted((a,b,a^b))) for a in range(1,1<<d) for b in range(a+1,1<<d)})
        cases=list(it.combinations(planes,3)) if d==3 else [tuple(R.sample(planes,R.randrange(1,11))) for _ in range(220)]
        for ps in cases:
            B=optimal(ps);W,P=approx(ps);ref=next(V for V in SP[d] if all(set(p)&span(V) for p in ps));assert len(B)==len(ref);assert len(P)<=len(B)<=len(W)<=2*len(B);S['abstract_plane_catalogs']+=1
    # N disjoint clauses; all pair sums equal. U = common sum has dimension 1,
    # no individual coordinate direction hits all planes, two coordinates do.
    for N in [2,3,4,8,32,128]:
        n=2*N;eq=[(3^(3<<(2*i)),0) for i in range(1,N)];clauses=[((2*i,0),(2*i+1,0)) for i in range(N)]
        d,forms=parity_affine(n,eq);ps=plane_catalog(forms,clauses);B=optimal(ps);assert len(B)==1
        assert all(not all(hit(basis([v]),p) for p in ps) for v,c in forms)
        v,w=count(d,forms,clauses,B);assert v==1+(1<<N);assert valid(w,eq,clauses);S['large_gap_cases']+=1
    # Affine global relation despite nonaffine individual clauses: x=y encoded by two clauses.
    # The clausewise condition is not a necessary semantic global backdoor criterion.
    forms=[(1,0),(2,0)];cl=[((0,0),(1,1)),((0,1),(1,0))];assert len(optimal(plane_catalog(forms,cl)))==1
    assert {x for x in range(4) if valid(x,[],cl)}=={0,3};S['semantic_scope_controls']+=1
    scc_checks()
    print(json.dumps(dict(sorted(S.items())),sort_keys=True))
if __name__=='__main__':run()
