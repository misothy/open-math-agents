"""R245: row-major suffix evaluator for two-sparse permanent witnesses.
Independent brute evaluation of the original polynomial, exact modular arithmetic.
"""
from itertools import product, permutations
from collections import Counter, defaultdict
import random


def code(j, ell):
    return tuple((j >> k) & 1 for k in range(ell))


def lit(a, y):
    return y if a else 1-y


def eq(a,b,q):
    v=1
    for x,y in zip(a,b):v=v*(1-x-y+2*x*y)%q
    return v


def sel(X, row, ell, q):
    return sum(x*prodmod((lit(a,b) for a,b in zip(code(j,ell),row)),q)
               for j,x in enumerate(X))%q


def prodmod(xs,q):
    z=1
    for x in xs:z=z*x%q
    return z


def witness(X, y, q):
    n=len(X);ell=(n-1).bit_length() if n else 0
    rows=[y[i*ell:(i+1)*ell] for i in range(n)]
    return prodmod((sel(X[i],rows[i],ell,q) for i in range(n)),q)*prodmod(
        (1-eq(rows[i],rows[j],q) for i in range(n) for j in range(i+1,n)),q)%q


def brute_suffix(X, pref,q):
    n=len(X);ell=(n-1).bit_length() if n else 0
    return sum(witness(X,pref+t,q) for t in product((0,1),repeat=n*ell-len(pref)))%q


def brute_matching(options,q):
    return sum(prodmod((x[1] for x in picks),q) for picks in product(*options)
               if len({x[0] for x in picks})==len(picks))%q


def orient_matching(options,q, stats=None):
    """Sum weighted injections where each row has at most 2 distinct choices.
    Forced vertices propagated; tree components summed over possible unused root;
    unicyclic components use two choices of the non-tree edge. No divisions.
    """
    opts=[dict((j,w%q) for j,w in row if w%q) for row in options]
    assert all(len(row)<=2 for row in opts)
    factor=1
    while True:
        if any(not row for row in opts):return 0
        s=next((i for i,row in enumerate(opts) if len(row)==1),None)
        if s is None:break
        j,w=next(iter(opts.pop(s).items()));factor=factor*w%q
        for row in opts:row.pop(j,None)
        if stats is not None:stats['forced']+=1
    if not opts:return factor
    adj=defaultdict(list)
    endpoints=[]
    for i,row in enumerate(opts):
        u,v=row;endpoints.append((u,v));adj[u].append((v,i));adj[v].append((u,i))
    visited=set()
    for start in adj:
        if start in visited:continue
        vs={start};es=set();todo=[start];tree=set()
        for u in todo:
            for v,e in adj[u]:
                es.add(e)
                if v not in vs:vs.add(v);todo.append(v);tree.add(e)
        visited.update(vs)
        if len(es)>len(vs):
            if stats is not None:stats['overfull']+=1
            return 0
        assert len(tree)==len(vs)-1
        def orient(root):
            seen={root};queue=[root];z=1
            for u in queue:
                for v,e in adj[u]:
                    if e in tree and v not in seen:
                        seen.add(v);queue.append(v);z=z*opts[e][v]%q
            assert seen==vs
            return z
        if len(es)==len(vs)-1:
            if stats is not None:stats['tree']+=1
            sub=sum(orient(root) for root in vs)%q
        else:
            assert len(es)==len(vs)
            if stats is not None:stats['unicyclic']+=1
            (e,)=es-tree
            sub=sum(opts[e][v]*orient(v) for v in endpoints[e])%q
        factor=factor*sub%q
    return factor


def fast_suffix(X,pref,q,stats=None):
    n=len(X);ell=(n-1).bit_length() if n else 0
    if n==0:return 1%q
    if ell==0:return X[0][0]%q
    assert all(sum(x%q!=0 for x in row)<=2 for row in X)
    f,r=divmod(len(pref),ell)
    frozen=[pref[i*ell:(i+1)*ell] for i in range(f)]
    def finish(rows):
        # Includes completed partial row, if present; remaining rows Boolean.
        a=len(rows)
        const=prodmod((sel(X[i],row,ell,q) for i,row in enumerate(rows)),q)*prodmod(
            (1-eq(rows[i],rows[j],q) for i in range(a) for j in range(i+1,a)),q)%q
        opts=[]
        for i in range(a,n):
            opts.append([(j, x*prodmod((1-eq(row,code(j,ell),q) for row in rows),q)%q)
                         for j,x in enumerate(X[i]) if x%q])
        return const*orient_matching(opts,q,stats)%q
    if not r:return finish(frozen)
    # The partial row's suffix is restricted to the suffix of one of its nonzero labels.
    tails={code(j,ell)[r:] for j,x in enumerate(X[f]) if x%q}
    return sum(finish(frozen+[pref[f*ell:]+tail]) for tail in tails)%q


def permanent(X,q):
    return sum(prodmod((X[i][j] for i,j in enumerate(p)),q) for p in permutations(range(len(X))))%q


def run():
    rng=random.Random(245);stats=Counter();graph_cases=0;prefix_cases=0;symbolic_cases=0
    # Symbolic coefficient identity by direct literal and distinctness evaluation, not numerical interpolation.
    for n in range(5):
        ell=(n-1).bit_length() if n else 0
        # Accumulate selected monomials from every witness; use the actual Boolean witness factors.
        C=Counter()
        for y in product((0,1),repeat=n*ell):
            rows=[y[i*ell:(i+1)*ell] for i in range(n)]
            d=prodmod((1-eq(rows[i],rows[j],101) for i in range(n) for j in range(i+1,n)),101)
            if not d:continue
            picks=[[j for j in range(n) if prodmod((lit(a,b) for a,b in zip(code(j,ell),row)),101)] for row in rows]
            for p in product(*picks):C[p]+=d
        assert C==Counter({p:1 for p in permutations(range(n))})
        symbolic_cases+=1
    # Explicit weighted multigraphs with empty, forced, tree, cycle, parallel and overfull cases.
    cases=[[],[[]],[[(0,2)]],[[(0,2)],[(0,3)]],
           [[(0,2),(1,3)],[(1,4),(2,5)]],
           [[(0,1),(1,2)],[(1,3),(2,4)],[(2,5),(0,6)]],
           [[(0,2),(1,3)],[(0,4),(1,5)]],
           [[(0,1),(1,1)]]*3]
    for _ in range(600):
        n=rng.randrange(1,8);m=rng.randrange(0,9)
        cases.append([[(j,rng.randrange(-4,5)) for j in rng.sample(range(n),rng.randrange(min(2,n)+1))] for _ in range(m)])
    for opts in cases:
        for q in (2,3,5,6,7,11):
            assert orient_matching(opts,q,stats)==brute_matching(opts,q),(opts,q)
            graph_cases+=1
    for q in (2,3,5,6,7):
        for n in range(1,6):
            ell=(n-1).bit_length()
            for _ in range(12):
                X=[[0]*n for _ in range(n)]
                for row in X:
                    for j in rng.sample(range(n),rng.randrange(min(2,n)+1)):
                        row[j]=rng.randrange(1,q)
                # Explicit zero rows, repeated labels and two-sparse rows; arbitrary non-Boolean prefix.
                lengths={0,n*ell,rng.randrange(n*ell+1)}
                if n*ell: lengths.add(rng.randrange(max(0,n*ell-7),n*ell+1))
                # Exhaustive sums up to 32768; for n=5 use initial claim permanent independent enumeration.
                for l in lengths:
                    pref=tuple(rng.randrange(q) for _ in range(l))
                    target=permanent(X,q) if not l else brute_suffix(X,pref,q)
                    assert fast_suffix(X,pref,q,stats)==target,(X,pref,q,target)
                    prefix_cases+=1
    # All 2x2 matrices over F3, every prefix length, every prefix value.
    for flat in product(range(3),repeat=4):
        X=[flat[:2],flat[2:]]
        for l in range(3):
            for p in product(range(3),repeat=l):
                assert fast_suffix(X,p,3,stats)==brute_suffix(X,p,3)
                prefix_cases+=1
    # Non-Boolean frozen rows with repeated labels may produce nonzero suffix values;
    # cannot replace the original polynomial by a Boolean distinctness oracle.
    X=[[1,0],[1,0]]
    assert permanent(X,5)==0 and fast_suffix(X,(2,3),5)==witness(X,(2,3),5)!=0
    print(dict(symbolic_sizes=symbolic_cases,matching_comparisons=graph_cases,
               suffix_comparisons=prefix_cases,component_checks=dict(stats),negative_control='passed'))

if __name__=='__main__':run()
