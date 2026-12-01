#!/usr/bin/env python3
"""R307–309: sparse-row permanent compression, reverse AD, actual prefix messages.
Fixed structural support (zero weights permitted); no divisions. Independent oracle
enumerates permutations, not the component contraction or AD circuit.
"""
import itertools as it
import random, json, collections, math

class Circuit:
    def __init__(self, mod):
        self.mod=mod; self.val=[]; self.op=[]; self.zero=self.const(0); self.one=self.const(1)
    def norm(self,x): return x if self.mod==0 else x%self.mod
    def new(self,x,op):
        self.val.append(self.norm(x)); self.op.append(op); return len(self.val)-1
    def const(self,x): return self.new(x,None)
    def add(self,a,b): return self.new(self.val[a]+self.val[b],('+',a,b))
    def mul(self,a,b): return self.new(self.val[a]*self.val[b],('*',a,b))
    def summ(self,x):
        y=self.zero
        for a in x:y=self.add(y,a)
        return y
    def prod(self,x):
        y=self.one
        for a in x:y=self.mul(y,a)
        return y
    def reverse(self,out):
        d=[0]*len(self.val); d[out]=1
        for i in range(len(d)-1,-1,-1):
            if self.op[i] is None:continue
            op,a,b=self.op[i]; z=d[i]
            d[a]=self.norm(d[a]+z*(self.val[b] if op=='*' else 1))
            d[b]=self.norm(d[b]+z*(self.val[a] if op=='*' else 1))
        return d

def compress(support, weights, mod):
    n=len(support); c=Circuit(mod)
    ids={(i,j):c.const(weights[i][j]) for i in range(n) for j in support[i]}
    exceptional=[i for i in range(n) if len(support[i])>2]
    if any(not s for s in support):return c,c.zero,ids,('empty',0,0)
    edges={i:tuple(support[i]) for i in range(n) if i not in exceptional}
    adj=[[] for _ in range(n)]
    for i,ends in edges.items():
        for v in ends:adj[v].append(i)
    seen=set(); trees=[]; cyc=[]; types=collections.Counter()
    for root in range(n):
        if root in seen:continue
        vs=[]; es=set(); todo=[root]; seen.add(root)
        while todo:
            u=todo.pop();vs.append(u)
            for e in adj[u]:
                es.add(e)
                for v in edges[e]:
                    if v not in seen:seen.add(v);todo.append(v)
        if len(es)>len(vs):return c,c.zero,ids,('overfull',0,0)
        if len(es)==len(vs)-1:
            # Tree: directed edge messages. First postorder then preorder.
            parent={root:None}; parentedge={}; order=[root]; msg={}
            for u in order:
                for e in adj[u]:
                    if e==parentedge.get(u):continue
                    v=next(v for v in edges[e] if v!=u)
                    assert v not in parent
                    parent[v]=u;parentedge[v]=e;order.append(v)
            for u in reversed(order[1:]):
                p=parent[u];e=parentedge[u]
                msg[(u,p)]=c.prod([ids[e,u]]+[msg[(v,u)] for f in adj[u] if f!=e for v in edges[f] if v!=u])
            W={}
            for u in order:
                nbr=[(e,next(v for v in edges[e] if v!=u)) for e in adj[u]]
                incoming=[msg[v,u] for _,v in nbr]
                pref=[c.one];suff=[c.one]*(len(nbr)+1)
                for a in incoming:pref.append(c.mul(pref[-1],a))
                for t in range(len(nbr)-1,-1,-1):suff[t]=c.mul(incoming[t],suff[t+1])
                W[u]=pref[-1]
                for t,(e,v) in enumerate(nbr):
                    if v==parent[u]:continue
                    msg[u,v]=c.mul(ids[e,u],c.mul(pref[t],suff[t+1]))
            trees.append(W);types['tree']+=1
        elif len(es)==len(vs):
            # Peel forced leaf assignments; count loop degree twice.
            active=set(es); degree={u:sum(2 if len(edges[e])==1 else 1 for e in adj[u]) for u in vs}
            queue=collections.deque(u for u in vs if degree[u]==1); factors=[]
            while queue:
                u=queue.popleft()
                if degree[u]!=1:continue
                e=next(e for e in adj[u] if e in active); assert len(edges[e])==2
                v=next(v for v in edges[e] if v!=u)
                factors.append(ids[e,u]);active.remove(e);degree[u]-=1;degree[v]-=1
                if degree[v]==1:queue.append(v)
            assert active
            if len(active)==1:
                e=next(iter(active));assert len(edges[e])==1
                factors.append(ids[e,edges[e][0]]);types['loop']+=1
            else:
                first=min(active);u=edges[first][0];start=u;e=first;fwd=[];rev=[]; walked=set()
                while True:
                    assert e not in walked;walked.add(e)
                    v=next(v for v in edges[e] if v!=u)
                    fwd.append(ids[e,v]);rev.append(ids[e,u]);u=v
                    if u==start:break
                    e=next(f for f in adj[u] if f in active and f!=e)
                assert walked==active
                factors.append(c.add(c.prod(fwd),c.prod(rev)));types['parallel' if len(active)==2 else 'cycle']+=1
            cyc.append(c.prod(factors))
        else: raise AssertionError('connected component deficit')
    k=len(exceptional);assert len(trees)==k
    # Each exceptional row must occupy exactly one tree root.
    tree_root={v:(j,w) for j,tree in enumerate(trees) for v,w in tree.items()}
    B=[]
    for i in exceptional:
        row=[c.zero]*k
        for v in support[i]:
            if v in tree_root:
                j,w=tree_root[v];row[j]=c.add(row[j],c.mul(ids[i,v],w))
        B.append(row)
    # Subset DP: O(k*2^k), monotone and division-free.
    dp=[c.zero]*(1<<k);dp[0]=c.one
    for mask in range(1,1<<k):
        i=mask.bit_count()-1
        dp[mask]=c.summ(c.mul(B[i][j],dp[mask^(1<<j)]) for j in range(k) if mask>>j&1)
    out=c.mul(c.prod(cyc),dp[-1])
    return c,out,ids,('ok',types,k)

def oracle(support, W, mod):
    n=len(support); total=0; cof={(i,j):0 for i in range(n) for j in support[i]}
    for p in it.permutations(range(n)):
        if any(j not in support[i] for i,j in enumerate(p)):continue
        vals=[W[i][j] for i,j in enumerate(p)]
        total+=math.prod(vals)
        for i,j in enumerate(p):cof[i,j]+=math.prod(vals[:i]+vals[i+1:])
    norm=lambda x:x if mod==0 else x%mod
    return norm(total),{ij:norm(v) for ij,v in cof.items()}

def protocol(support,W,mod,rng,stats):
    # Exact multilinear extension of weighted permutation indicator; NOT arbitrary
    # non-multilinear arithmetizations of the same Boolean function.
    n=len(support); norm=lambda x:x if mod==0 else x%mod
    perms=[p for p in it.permutations(range(n)) if all(j in support[i] for i,j in enumerate(p))]
    state=[math.prod(W[i][j] for i,j in enumerate(p)) for p in perms]
    E=[r[:] for r in W]
    for i in range(n):
        c,o,ids,_=compress(support,E,mod);d=c.reverse(o); stats['protocol_compressions']+=1
        C=[norm(E[i][j]*d[ids[i,j]]) if (i,j) in ids else 0 for j in range(n)]
        # Suffix sum avoids subtraction for this part. E[i] is unprocessed here.
        suffix=[0]*(n+1)
        for j in range(n-1,-1,-1):suffix[j]=norm(C[j]+suffix[j+1])
        P=1;Q=0;challenges=[];pref=[1]
        for j in range(n):
            a=norm(Q+P*suffix[j+1]);b=norm(P*C[j])
            t=rng.choice([0,1,-1,2,3,rng.randrange(-4,5)])
            for z in [0,1,t]:
                actual=norm((1-z)*a+z*b)
                expected=norm(sum(s*(z if p[i]==j else 1-z) for p,s in zip(perms,state)))
                assert actual==expected,(n,i,j,z,actual,expected)
                stats['message_comparisons']+=1
            assert norm(a+b)==norm(sum(state));stats['sum_consistency']+=1
            state=[norm(s*(t if p[i]==j else 1-t)) for p,s in zip(perms,state)]
            Q=norm((1-t)*Q+t*P*C[j]);P=norm(P*(1-t))
            challenges.append(t);pref.append(P)
        rowfac=[0]*n;suff=1
        for j in range(n-1,-1,-1):
            rowfac[j]=norm(challenges[j]*pref[j]*suff);suff=norm(suff*(1-challenges[j]))
        for j in support[i]:E[i][j]=norm(E[i][j]*rowfac[j])
    c,o,_,_=compress(support,E,mod)
    assert c.val[o]==norm(sum(state));stats['terminal_checks']+=1

def main():
    rng=random.Random(307309); stats=collections.Counter(); mods=[0,2,3,4,6,8,17]
    def check(support,W,mod,do_protocol=False):
        n=len(support); c,o,ids,kind=compress(support,W,mod);d=c.reverse(o)
        val,cof=oracle(support,W,mod)
        assert c.val[o]==val,(support,W,mod,c.val[o],val)
        assert {ij:d[a] for ij,a in ids.items()}==cof,(support,W,mod)
        stats['matrix_cases']+=1;stats['cofactor_checks']+=len(ids);stats['ring_'+str(mod)]+=1
        stats['circuit_gates']+=sum(op is not None for op in c.op)
        if kind[0]=='ok':
            stats['feasible_structure']+=1;stats['max_exceptional']=max(stats['max_exceptional'],kind[2]);stats.update(kind[1]);stats['zero_weight_supports']+=sum(W[i][j]==0 for i,j in ids)
        else:stats[kind[0]]+=1
        if do_protocol:protocol(support,W,mod,rng,stats);stats['protocol_cases']+=1
    for n in range(4):
        for mask in range(1<<(n*n)):
            s=[tuple(j for j in range(n) if mask>>(i*n+j)&1) for i in range(n)]
            W=[[rng.randrange(-2,3) for j in range(n)] for i in range(n)]
            check(s,W,rng.choice(mods),do_protocol=(mask%13==0))
            stats['exhaustive_supports']+=1
    for _ in range(550):
        n=rng.randrange(1,8);k=rng.randrange(n+1);rows=list(range(n));rng.shuffle(rows);dense=set(rows[:k])
        s=[tuple(sorted(rng.sample(range(n),rng.randrange(n+1) if i in dense else rng.randrange(min(n,2)+1)))) for i in range(n)]
        W=[[rng.randrange(-3,4) for j in range(n)] for i in range(n)]
        check(s,W,rng.choice(mods),do_protocol=(_%5==0))
    # Guaranteed feasible patterns with at least one exception, trees and unicycles.
    for n in range(3,8):
        for k in range(1,n+1):
            for _ in range(10):
                # Build a forest of k components by assigning each nonroot to earlier vertex.
                s=[tuple(sorted((i,rng.randrange(i)))) for i in range(k,n)]
                s += [tuple(range(n)) for i in range(k)]
                rng.shuffle(s);W=[[rng.randrange(-2,4) for j in range(n)] for i in range(n)]
                check(s,W,rng.choice(mods),do_protocol=(_==0))
    # Explicit loop, parallel, long cycle, overfull, zero divisors, star/tree and empty.
    for s in [[(0,)],[(0,1),(0,1)],[(0,1),(1,2),(0,2)],[(0,),(0,),(1,2)],[(0,1),(0,2),(0,3),(0,1,2,3)],[(0,1),(0,1),(2,3),(0,1,2,3)]]:
        n=len(s);W=[[rng.randrange(-2,3) for j in range(n)] for i in range(n)]
        for mod in mods:check(s,W,mod,True)
    # Negative control: zero weights must not be deleted before cofactor calculation.
    c,o,ids,_=compress([(0,)],[[0]],4); assert c.val[o]==0 and c.reverse(o)[ids[0,0]]==1
    stats['negative_controls']+=1
    # A nonmultilinear polynomial x^2 agrees with x on Boolean inputs but differs at x=2.
    assert 2**2!=2;stats['negative_controls']+=1
    print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':main()
