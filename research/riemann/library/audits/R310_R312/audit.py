#!/usr/bin/env python3
"""Component-ordered adaptive permanent witness prover; direct permutation oracle."""
import collections, itertools, math, random, json

class Ring:
    def __init__(self,mod): self.mod=mod; self.ops=0
    def norm(self,x): return x%self.mod if self.mod else x
    def add(self,a,b): self.ops+=1; return self.norm(a+b)
    def mul(self,a,b): self.ops+=1; return self.norm(a*b)
    def sub(self,a,b): self.ops+=1; return self.norm(a-b)
    def prod(self,ls):
        x=1
        for y in ls:x=self.mul(x,y)
        return x
    def sum(self,ls):
        x=0
        for y in ls:x=self.add(x,y)
        return x

def suffix(R,ls):
    s=[1]*(len(ls)+1)
    for i in range(len(ls)-1,-1,-1):s[i]=R.mul(ls[i],s[i+1])
    return s

class Subsets:
    """One fixed sequence of k vectors; process in order with adaptive replacement."""
    def __init__(self,R,rows,stats):
        self.R=R; self.rows=rows; self.k=len(rows); self.full=(1<<self.k)-1; self.stats=stats
        k=self.k; self.S=[0]*(1<<k); self.S[0]=1
        # All suffix subsets, each uses exactly the last |mask| vectors.
        for mask in range(1,1<<k):
            i=k-mask.bit_count(); self.S[mask]=R.sum(R.mul(rows[i][j],self.S[mask^(1<<j)]) for j in bits(mask))
            stats['suffix_transitions']+=mask.bit_count()
        self.layers=[[] for _ in range(k+1)]
        for mask in range(1<<k):self.layers[mask.bit_count()].append(mask)
        self.F={0:1};self.i=0
    def initial(self):return self.S[self.full]
    def derivatives(self):
        R=self.R; d=[0]*self.k
        for mask,v in self.F.items():
            for j in bits(self.full^mask):
                d[j]=R.add(d[j],R.mul(v,self.S[self.full^mask^(1<<j)]));self.stats['derivative_transitions']+=1
        return d
    def update(self,row):
        R=self.R; f={}
        for mask in self.layers[self.i+1]:
            f[mask]=R.sum(R.mul(row[j],self.F[mask^(1<<j)]) for j in bits(mask));self.stats['prefix_transitions']+=mask.bit_count()
        self.F=f;self.i+=1
    def final(self):assert self.i==self.k;return self.F[self.full]

def bits(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask^=b

def structure(s):
    n=len(s); exc=[i for i,row in enumerate(s) if len(row)>2]
    if any(not row for row in s):return None
    adj=[[] for _ in s]; seen=set(); trees=[]; cycles=[]
    for i,row in enumerate(s):
        if len(row)<=2:
            for v in row:adj[v].append(i)
    for root in range(n):
        if root in seen:continue
        vs=[root];seen.add(root);es=set()
        for u in vs:
            for e in adj[u]:
                es.add(e)
                for v in s[e]:
                    if v not in seen:seen.add(v);vs.append(v)
        if len(es)>len(vs):return None
        if len(es)==len(vs)-1:
            children={v:[] for v in vs}; parent={root:None}; order=[root]
            for u in order:
                for e in adj[u]:
                    v=next(v for v in s[e] if v!=u)
                    if v==parent[u]:continue
                    assert v not in parent;parent[v]=u;children[u].append((e,v));order.append(v)
            trees.append((root,order,children))
        else:
            assert len(es)==len(vs)
            deg={v:sum(2 if len(s[e])==1 else 1 for e in adj[v]) for v in vs};active=set(es);forced=[]
            todo=collections.deque(v for v in vs if deg[v]==1)
            while todo:
                u=todo.popleft()
                if deg[u]!=1:continue
                e=next(e for e in adj[u] if e in active);v=next(v for v in s[e] if v!=u)
                forced.append((e,u));active.remove(e);deg[u]-=1;deg[v]-=1
                if deg[v]==1:todo.append(v)
            core=[]
            if len(active)==1:
                e=next(iter(active));assert len(s[e])==1;forced.append((e,s[e][0]))
            else:
                e=min(active);u=s[e][0];start=u
                while True:
                    v=next(v for v in s[e] if v!=u);core.append((e,v,u));u=v;active.remove(e)
                    if u==start:break
                    e=next(e for e in adj[u] if e in active)
                assert not active
            cycles.append((forced,core))
    assert len(trees)==len(exc)
    return trees,cycles,exc

def roots(R,E,tree):
    root,order,children=tree; down={}; up={root:1}; W={}
    for u in reversed(order):down[u]=R.prod(R.mul(E[e][v],down[v]) for e,v in children[u])
    for u in order:
        cs=children[u];a=[R.mul(E[e][v],down[v]) for e,v in cs];ss=suffix(R,a);p=up[u]
        W[u]=R.mul(p,ss[0])
        for i,(e,v) in enumerate(cs):
            up[v]=R.mul(E[e][u],R.mul(p,ss[i+1]));p=R.mul(p,a[i])
    return W

def prover(s,weights,mod,mode,challenge,stats):
    R=Ring(mod);n=len(s);E=[{j:R.norm(weights[i][j]) for j in row} for i,row in enumerate(s)]; used=set()
    def row(i,C):
        # C is the global weight of permutations selecting column j, before row i.
        assert i not in used;used.add(i);stats['rows']+=1
        js=tuple(range(n)) if mode=='full' else s[i]
        # Do not evaluate unsupported entries; C.get supplies zero.
        ss=[0]*(len(js)+1)
        for t in range(len(js)-1,-1,-1):ss[t]=R.add(C.get(js[t],0),ss[t+1])
        P=1;Q=0;ts=[];pref=[1]
        for t,j in enumerate(js):
            c=C.get(j,0);a=R.add(Q,R.mul(P,ss[t+1]));b=R.mul(P,c)
            z=challenge(i,j,a,b); f=R.sub(1,z)
            Q=R.add(R.mul(f,Q),R.mul(z,b));P=R.mul(P,f);pref.append(P);ts.append((z,f));stats['coordinates']+=1
        suf=1
        for t in range(len(js)-1,-1,-1):
            j=js[t];z,f=ts[t]
            if j in E[i]:E[i][j]=R.mul(E[i][j],R.mul(z,R.mul(pref[t],suf)))
            suf=R.mul(suf,f)
    S=structure(s)
    if S is None:
        for i in range(n):row(i,{})
        stats['infeasible']+=1;stats['ops']+=R.ops;return 0
    trees,cycles,exc=S;k=len(exc); stats['feasible']+=1;stats['trees']+=k;stats['unicycles']+=len(cycles)
    W={};T={}
    for t,tree in enumerate(trees):
        w=roots(R,E,tree);W.update(w);T.update({v:t for v in w})
    by_tree=[[] for _ in trees]
    for i,e in enumerate(exc):
        for v in s[e]:
            if v in T:by_tree[T[v]].append((i,e,v))
    def column(t):
        a=[0]*k
        for i,e,v in by_tree[t]:a[i]=R.add(a[i],R.mul(E[e][v],W[v]))
        return a
    B=[column(t) for t in range(k)]
    dp=Subsets(R,B,stats)
    def cycval(c):
        forced,core=c;z=R.prod(E[e][v] for e,v in forced)
        if core:z=R.mul(z,R.add(R.prod(E[e][a] for e,a,b in core),R.prod(E[e][b] for e,a,b in core)))
        return z
    cs=suffix(R,[cycval(c) for c in cycles]);Z=1
    for t,(forced,core) in enumerate(cycles):
        outside=R.mul(dp.initial(),R.mul(Z,cs[t+1]));fs=suffix(R,[E[e][v] for e,v in forced]);p=1
        coreval=R.add(R.prod(E[e][a] for e,a,b in core),R.prod(E[e][b] for e,a,b in core)) if core else 1
        for j,(e,v) in enumerate(forced):
            row(e,{v:R.prod([outside,p,fs[j+1],coreval,E[e][v]])});p=R.mul(p,E[e][v]);stats['forced_rows']+=1
        if core:
            sa=suffix(R,[E[e][a] for e,a,b in core]);sb=suffix(R,[E[e][b] for e,a,b in core]);pa=pb=1;ext=R.mul(outside,p)
            for j,(e,a,b) in enumerate(core):
                row(e,{a:R.prod([ext,pa,sa[j+1],E[e][a]]),b:R.prod([ext,pb,sb[j+1],E[e][b]])})
                pa=R.mul(pa,E[e][a]);pb=R.mul(pb,E[e][b]);stats['cycle_rows']+=1
            p=R.mul(p,R.add(pa,pb))
        Z=R.mul(Z,p)
    # Tree phase: replace compressed columns one at a time.
    def pair(a,b):return R.mul(a[0],b[0]),R.add(R.mul(a[0],b[1]),R.mul(a[1],b[0]))
    for t,tree in enumerate(trees):
        root,order,ch=tree;d=dp.derivatives();q={v:0 for v in order}
        for i,e,v in by_tree[t]:q[v]=R.add(q[v],R.prod([Z,d[i],E[e][v]]))
        vals={}; tails={}
        for u in reversed(order):
            cs=ch[u];ss=[(1,0)]*(len(cs)+1)
            for j in range(len(cs)-1,-1,-1):
                e,v=cs[j];N,Y=vals[v];ss[j]=pair((R.mul(E[e][v],N),R.mul(E[e][u],Y)),ss[j+1])
            N,Y=ss[0];vals[u]=(N,R.add(R.mul(q[u],N),Y));tails[u]=ss
        # Each child subtree is still untouched when its parent edge is processed.
        # Explicit DFS stack: safe on long paths as well as shallow trees.
        stack=[[root,0,1,0,(1,0)]]
        while stack:
            u,alpha,beta,j,p=stack[-1]
            if j==len(ch[u]):
                N,Y=p[0],R.add(R.mul(q[u],p[0]),p[1]);stack.pop()
                if stack:
                    parent=stack[-1];e,v=ch[parent[0]][parent[3]];assert v==u
                    parent[4]=pair(parent[4],(R.mul(E[e][v],N),R.mul(E[e][parent[0]],Y)));parent[3]+=1;stats['tree_edges']+=1
                continue
            e,v=ch[u][j];ON,OY=pair(p,tails[u][j+1]);N,Y=vals[v]
            ca=R.add(R.mul(R.add(alpha,R.mul(beta,q[u])),ON),R.mul(beta,OY));cb=R.mul(beta,ON)
            row(e,{v:R.prod([ca,E[e][v],N]),u:R.prod([cb,E[e][u],Y])})
            stack.append([v,R.mul(ca,E[e][v]),R.mul(cb,E[e][u]),0,(1,0)])
        W.update(roots(R,E,tree));B[t]=column(t);dp.update(B[t])
    assert dp.i==k
    # Exceptional phase: transpose final columns, process each row once.
    dp2=Subsets(R,[[B[t][i] for t in range(k)] for i in range(k)],stats)
    assert dp.final()==dp2.initial()
    for i,e in enumerate(exc):
        d=dp2.derivatives();C={v:R.prod([Z,d[T[v]],W[v],E[e][v]]) for v in s[e] if v in T};row(e,C)
        a=[0]*k
        for v in s[e]:
            if v in T:a[T[v]]=R.add(a[T[v]],R.mul(W[v],E[e][v]))
        dp2.update(a);stats['exceptional_rows']+=1
    assert len(used)==n and len(set(used))==n;out=R.mul(Z,dp2.final());stats['ops']+=R.ops
    return out

def run():
    rng=random.Random(310312);stats=collections.Counter(); mods=[0,2,3,4,6,8,17];maxratio=0
    def check(s,mod):
        nonlocal maxratio
        n=len(s);W=[[rng.randrange(-2,4) for _ in range(n)] for _ in range(n)];perms=[p for p in itertools.permutations(range(n)) if all(p[i] in s[i] for i in range(n))];norm=lambda x:x%mod if mod else x
        for mode in ('full','sparse'):
            st=[norm(math.prod(W[i][j] for i,j in enumerate(p))) for p in perms];local=collections.Counter();seen=set()
            def challenge(i,j,a,b):
                assert (i,j) not in seen;seen.add((i,j));expected=[norm(sum(v for p,v in zip(perms,st) if (p[i]==j)==bool(z))) for z in (0,1)];assert [a,b]==expected,(s,mod,mode,i,j,a,b,expected)
                assert norm(a+b)==norm(sum(st));z=norm(rng.choice([0,1,-1,2,3, a+b+1]))
                assert norm((1-z)*a+z*b)==norm(sum(v*(z if p[i]==j else 1-z) for p,v in zip(perms,st)))
                for t,p in enumerate(perms):st[t]=norm(st[t]*(z if p[i]==j else 1-z))
                local['oracle_messages']+=3;local['consistency']+=1;return z
            out=prover(s,W,mod,mode,challenge,local);assert out==norm(sum(st));assert len(seen)==(n*n if mode=='full' else sum(map(len,s)))
            k=sum(len(r)>2 for r in s);m=sum(map(len,s));base=2+n+m+k*(1<<k)+(n*n if mode=='full' else m)
            maxratio=max(maxratio,local['ops']/base);assert local['ops']<=80*base
            if structure(s) is not None:
                # Each of the two sequences costs k 2^(k-1) transitions per pass.
                expected=k*(1<<k) if k else 0
                for key in ('suffix_transitions','prefix_transitions','derivative_transitions'):assert local[key]==expected,(k,key,local[key],expected)
            local['terminal_checks']+=1;stats.update(local);stats[mode+'_cases']+=1;stats['ring_'+str(mod)]+=1
    for n in range(4):
        for mask in range(1<<(n*n)):
            check([tuple(j for j in range(n) if mask>>(i*n+j)&1) for i in range(n)],rng.choice(mods));stats['exhaustive_supports']+=1
    for _ in range(240):
        n=rng.randrange(1,8);s=[tuple(sorted(rng.sample(range(n),rng.randrange(n+1)))) for _ in range(n)];check(s,rng.choice(mods))
    for n in range(3,8):
        for k in range(1,n+1):
            for _ in range(6):
                s=[tuple(sorted((i,rng.randrange(i)))) for i in range(k,n)]+[tuple(range(n)) for i in range(k)];rng.shuffle(s);check(s,rng.choice(mods))
    # Mixed structural tree and cycle/loop/parallel; explicit dense, star, forced pendant.
    for s in [[(0,)],[(0,1),(0,1)],[(0,1),(1,2),(0,2)],[(0,),(0,1),(1,2)],[(0,1),(0,1),(2,3),(0,1,2,3)],[(0,1),(1,2),(2,3),(3,4),(0,1,2,3,4)],[(0,1),(0,2),(0,3),(0,4),(0,1,2,3,4)],[(0,),(1,2),(1,2),(3,4),(3,4,5),(0,3,5)]]:
        for mod in mods:check(s,mod)
    # Long paths: exactly three admissible roots, independent explicit permutations.
    for n in (128,512,2048):
        rr=(0,n//2,n-1);s=[(i,i+1) for i in range(n-1)]+[rr]
        W=[{j:rng.randrange(-2,4) for j in row} for row in s];mod=17
        perms=[tuple(i if i<r else i+1 for i in range(n-1))+(r,) for r in rr]
        state=[math.prod(W[i][j] for i,j in enumerate(p))%mod for p in perms];loc=collections.Counter()
        def challenge(i,j,a,b):
            exp=[sum(v for p,v in zip(perms,state) if (p[i]==j)==bool(z))%mod for z in (0,1)]
            assert [a,b]==exp;z=(a+2*b+3)%mod
            for t,p in enumerate(perms):state[t]=state[t]*(z if p[i]==j else 1-z)%mod
            stats['long_path_comparisons']+=2;return z
        assert prover(s,W,mod,'sparse',challenge,loc)==sum(state)%mod
        assert loc['coordinates']==2*(n-1)+3 and loc['tree_edges']==n-1
        assert loc['ops']<=80*(2+n+2*sum(map(len,s))+2)
        stats['long_path_cases']+=1;stats['long_path_ops']+=loc['ops']
    # Actual negative controls: unsupported fixed coordinate changes full extension;
    # suffix cache cannot be used if unprocessed vectors are changed out of order.
    s=[(0,),(1,)];W=[{0:7},{1:1}]
    def fixed(i,j,a,b):return 1 if i==j else (2 if (i,j)==(0,1) else 0)
    assert prover(s,W,0,'full',fixed,collections.Counter())==-7
    assert prover(s,W,0,'sparse',fixed,collections.Counter())==7
    r=Ring(0);dp=Subsets(r,[[1,2],[3,4]],collections.Counter())
    assert dp.derivatives()==[4,3] and dp.derivatives()!=[11,7]
    stats['negative_controls']=2
    stats['max_normalized_ops_milli']=round(1000*maxratio)
    print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':run()
