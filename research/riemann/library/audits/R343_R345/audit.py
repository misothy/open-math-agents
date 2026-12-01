#!/usr/bin/env python3
"""R343–345: canonical closure model bijection, degree, clique reduction, exact counts."""
from collections import Counter, defaultdict
from itertools import combinations, product
from functools import reduce
from operator import xor
import random, json

def bits(s):
    while s:
        t=s&-s; yield t.bit_length()-1; s^=t

def subsets(s):
    t=s
    while True:
        yield t
        if not t: break
        t=(t-1)&s

def syndrome(x,cols): return reduce(xor,(cols[i] for i in bits(x)),0)
def sat(x,F): return all(any(((x>>i)&1)==b for i,b in c) for c in F)

def base_model(n,F):
    adj=[[] for _ in range(2*n)]; rev=[[] for _ in adj]
    for c in F:
        if not c: return None
        a,b=(c[0],c[-1]); u=2*a[0]+a[1]; v=2*b[0]+b[1]
        for i,j in [(u^1,v),(v^1,u)]: adj[i].append(j); rev[j].append(i)
    seen=set(); order=[]
    def dfs(v):
        seen.add(v)
        for u in adj[v]:
            if u not in seen: dfs(u)
        order.append(v)
    for v in range(2*n):
        if v not in seen: dfs(v)
    comp=[-1]*(2*n)
    def visit(v,c):
        comp[v]=c
        for u in rev[v]:
            if comp[u]<0: visit(u,c)
    c=0
    for v in reversed(order):
        if comp[v]<0: visit(v,c); c+=1
    if any(comp[2*i]==comp[2*i+1] for i in range(n)): return None
    x=sum((comp[2*i+1]>comp[2*i])<<i for i in range(n))
    assert sat(x,F); return x

class Model:
    def __init__(self,n,F,cols,base):
        self.base=base; self.cols=cols
        reach=[1<<i for i in range(n)]; forbidden=[]
        for c in F:
            nc=[(i,b^((base>>i)&1)) for i,b in c]
            assert any(b==0 for _,b in nc)
            if all(b==0 for _,b in nc): forbidden.append(reduce(int.__or__,(1<<i for i,_ in nc),0))
            else:
                i=next(i for i,b in nc if b==0); j=next(i for i,b in nc if b==1)
                reach[i]|=1<<j
        for k in range(n):
            for i in range(n):
                if reach[i]>>k&1: reach[i]|=reach[k]
        # Equal reachability sets iff same SCC. Only feasible principal closures.
        valid=lambda y: all(y&f!=f for f in forbidden)
        self.C=sorted({c for c in reach if valid(c)})
        self.N=len(self.C); self.full=(1<<self.N)-1
        self.conf=[0]*self.N
        for i,j in combinations(range(self.N),2):
            a,b=self.C[i],self.C[j]
            if a&b==a or a&b==b or not valid(a|b): self.conf[i]|=1<<j; self.conf[j]|=1<<i
        merged=defaultdict(int)
        for v,a in enumerate(cols):
            p=sum((bool(c>>v&1))<<i for i,c in enumerate(self.C))
            if p: merged[p]^=a
        self.P={p:a for p,a in merged.items() if a}
        self.degree=max((p.bit_count() for p in self.P),default=0)
        self.inter=[v for v in self.conf]
        for p in self.P:
            for i in bits(p): self.inter[i]|=p^(1<<i)
    def union(self,s): return reduce(int.__or__,(self.C[i] for i in bits(s)),0)
    def allowed(self,s): return all(not(self.conf[i]&s) for i in bits(s))
    def syn(self,s): return reduce(xor,(a for p,a in self.P.items() if p&s),0)
    def term(self,slots):
        if -1 in slots: return 0
        p=sum(1<<i for i in set(slots))
        return reduce(xor,(a for P,a in self.P.items() if P&p==p),0)

def basis(labels,b):
    B={}
    for i,a in enumerate(labels):
        s=1<<i
        while a:
            k=a.bit_length()-1
            if k not in B: B[k]=(a,s); break
            x,t=B[k]; a^=x; s^=t
    s=0
    while b:
        k=b.bit_length()-1
        if k not in B:return 0,None
        a,t=B[k]; b^=a;s^=t
    return 1<<(len(labels)-len(B)),s

def vertex_cover(adj):
    # Exact small test implementation; bounded-depth branching is the FPT algorithm.
    def find(rem,k):
        for i in bits(rem):
            if adj[i]&rem:
                if k==0:return None
                j=next(bits(adj[i]&rem))
                for v in (i,j):
                    s=find(rem^(1<<v),k-1)
                    if s is not None:return s|(1<<v)
                return None
        return 0
    for k in range(len(adj)+1):
        s=find((1<<len(adj))-1,k)
        if s is not None:return s

def count_cover(M,K,b):
    assert all(not(M.inter[i]&~K) for i in bits(M.full^K))
    total=0; witness=None; visits=0
    for s in subsets(K):
        if not M.allowed(s):continue
        visits+=1; blocked=reduce(int.__or__,(M.conf[i] for i in bits(s)),0)
        R=M.full&~K&~blocked; idx=list(bits(R)); labels={i:0 for i in idx}; target=b
        for p,a in M.P.items():
            if p&s:target^=a
            elif p&R:
                u=p&R; assert u.bit_count()==1; labels[u.bit_length()-1]^=a
        c,choice=basis([labels[i] for i in idx],target);total+=c
        if c: witness=s|sum(1<<idx[i] for i in bits(choice))
    return total,witness,visits

def rank(cols):
    B={}
    for a in cols:
        while a:
            k=a.bit_length()-1
            if k not in B:B[k]=a;break
            a^=B[k]
    return len(B)

def check_instance(n,F,cols,stats,rng,all_targets=False):
    base=base_model(n,F); models=[x for x in range(1<<n) if sat(x,F)]
    stats['instances']+=1;stats['original_assignments']+=1<<n
    if base is None:
        assert not models;stats['unsat_2cnf']+=1;return
    M=Model(n,F,cols,base); r=rank(cols);stats['satisfiable_2cnf']+=1
    stats['max_generators']=max(stats['max_generators'],M.N)
    vals=[M.syn(s) for s in range(1<<M.N)]
    for s,val in enumerate(vals): assert val==syndrome(M.union(s),cols)
    stats['syndrome_values']+=len(vals)
    coeff=vals[:]
    for i in range(M.N):
        for s in range(len(vals)):
            if s>>i&1:coeff[s]^=coeff[s^(1<<i)]
    assert M.degree==max((i.bit_count() for i,c in enumerate(coeff) if c),default=0)
    stats['mobius_coefficients']+=len(coeff);stats['degree_checks']+=1
    canon={};small={}
    for s in range(len(vals)):
        if M.allowed(s):
            y=M.union(s)^base;assert y not in canon;canon[y]=s
            b=syndrome(y,cols)
            small[b]=min(s.bit_count(),small.get(b,10**9))
    assert set(canon)==set(models);assert all(k<=r for k in small.values())
    stats['canonical_models']+=len(canon);stats['small_witness_syndromes']+=len(small)
    K=vertex_cover(M.inter);stats['max_cover']=max(stats['max_cover'],K.bit_count())
    targets=list(range(1<<max((a.bit_length() for a in cols),default=0))) if all_targets else [0,rng.randrange(1<<max((a.bit_length() for a in cols),default=0)),syndrome(rng.choice(models),cols)]
    hist=Counter(syndrome(x,cols) for x in models)
    for target in targets:
        c,s,v=count_cover(M,K,target^syndrome(base,cols));assert c==hist[target]
        if c: assert M.allowed(s) and syndrome(M.union(s)^base,cols)==target
        stats['count_comparisons']+=1;stats['cover_assignments']+=v
    # Verify actual local profile tables and reduction to a clique for a bounded test.
    k=min(r,3); delta=min(M.degree,k)
    if n<=7 and k and M.N<=5:
        slotsets=[T for d in range(1,delta+1) for T in combinations(range(k),d)]
        domain=range(-1,M.N); tuples=[]
        for a in product(domain,repeat=k):
            pos=[i for i in a if i>=0]
            if len(pos)!=len(set(pos)) or not M.allowed(sum(1<<i for i in pos)):continue
            profile=tuple(M.term(tuple(a[i] for i in T)) for T in slotsets)
            assert reduce(xor,profile,0)==M.syn(sum(1<<i for i in pos))
            tuples.append((a,profile));stats['profile_tuple_checks']+=1
        if tuples:
            profs=[rng.choice(tuples)[1]]
            if slotsets:
                bad=list(profs[0]);bad[0]^=1;profs.append(tuple(bad))
            for prof in profs:
                # Explicit colored graph: one vertex per partial assignment;
                # original-slot pairs enforce compatibility, all overlaps agree.
                groups=[[( (i,j), ) for j in domain] for i in range(k)]
                for T,a in zip(slotsets,prof):
                    groups.append([tuple(zip(T,x)) for x in product(domain,repeat=len(T)) if M.term(x)==a])
                def edge(A,B):
                    z=dict(A)
                    for i,j in B:
                        if i in z and z[i]!=j:return False
                        z[i]=j
                    real=[v for v in z.values() if v>=0]
                    return len(real)==len(set(real)) and M.allowed(sum(1<<v for v in real))
                groups.sort(key=len)
                def dfs(i,chosen):
                    if i==len(groups):return True
                    for x in groups[i]:
                        stats['clique_search_nodes']+=1
                        if all(edge(x,y) for y in chosen) and dfs(i+1,chosen+[x]):return True
                    return False
                got=dfs(0,[]);expected=any(q==prof for _,q in tuples)
                assert got==expected;stats['profile_clique_checks']+=1

def main():
    rng=random.Random(343345); stats=Counter()
    # All sets of the 4 binary distinct-variable clauses on two vars,
    # all 4 subsets of unary polarities per variable, all 2-bit columns.
    clauses=[((0,a),(1,b)) for a,b in product(range(2),repeat=2)]+[((i,b),) for i,b in product(range(2),repeat=2)]
    for mask in range(1<<len(clauses)):
        F=[clauses[i] for i in bits(mask)]
        for cols in product(range(4),repeat=2):check_instance(2,F,cols,stats,rng,True)
    for n in range(1,10):
        for _ in range(100):
            F=[];base=rng.randrange(1<<n); r=rng.randrange(0,5)
            for _ in range(rng.randrange(0,3*n+1)):
                c=tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.choice([1,2,2,2])))
                if rng.randrange(4) or sat(base,[c]):F.append(c)
            if rng.randrange(2):F=[c for c in F if sat(base,[c])]
            cols=[rng.randrange(1<<r) for _ in range(n)]
            check_instance(n,F,cols,stats,rng,n<=5)
    # Parsimonious Multicolored Clique reduction, explicitly count cliques.
    for k in range(1,5):
        for _ in range(40):
            sizes=[rng.randrange(1,4) for _ in range(k)];color=[i for i,s in enumerate(sizes) for _ in range(s)];n=len(color)
            edges={(i,j) for i,j in combinations(range(n),2) if color[i]!=color[j] and rng.randrange(2)}
            F=[((i,0),(j,0)) for i,j in combinations(range(n),2) if (i,j) not in edges]
            cols=[1<<i for i in color];M=Model(n,F,cols,0);assert M.degree==1
            groups=[[v for v in range(n) if color[v]==i] for i in range(k)]
            expected=sum(all(tuple(sorted((i,j))) in edges for i,j in combinations(t,2)) for t in product(*groups))
            K=vertex_cover(M.inter); c,s,v=count_cover(M,K,(1<<k)-1);assert c==expected
            stats['parsimonious_clique_instances']+=1
    # Cancellation negative control: repeated columns identical predecessor supports.
    M=Model(3,[((0,0),(1,1)),((1,0),(0,1))],[1,1,2],0)
    assert M.degree==1 and M.syn(1)==syndrome(M.union(1),[1,1,2]);stats['cancellation_controls']+=1
    # Many noninteracting SCCs: 128 free bits, 17 independent equations, no cover.
    n=128;cols=[1<<(i%17) for i in range(n)];M=Model(n,[],cols,0)
    assert M.degree==1 and not any(M.inter)
    c,s,v=count_cover(M,0,131071);assert c==1<<111 and M.syn(s)==131071
    stats['large_exact_count_bits']=c.bit_length();stats['large_variables']=n
    # 12 stars: the center implies every leaf. Each component with odd
    # total parity has 2^9 solutions with center=0, one with center=1.
    groups=12; leaves=10; n=groups*(leaves+1)
    centers=[i*(leaves+1) for i in range(groups)]
    F=[((v,0),(v+j,1)) for v in centers for j in range(1,leaves+1)]
    cols=[1<<(i//(leaves+1)) for i in range(n)];M=Model(n,F,cols,0)
    K=sum(1<<M.C.index(((1<<(leaves+1))-1)<<v) for v in centers)
    c,s,v=count_cover(M,K,(1<<groups)-1)
    assert M.degree==2 and c==513**groups and v==1<<groups
    assert M.allowed(s) and M.syn(s)==(1<<groups)-1
    stats['large_cover_variables']=n;stats['large_cover_assignments']=v;stats['large_cover_exact_count']=c
    print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':main()
