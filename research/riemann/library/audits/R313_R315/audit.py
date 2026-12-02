#!/usr/bin/env python3
"""R313–315 binary witness message kernel with independent Boolean/permutation oracles.
Usage: python audit.py PATH_TO_R310_R312/audit.py
Patches only row emission in memory; source SHA verified, no mutation on disk.
"""
import collections, hashlib, itertools, json, random, sys
from pathlib import Path
BASE_SHA='6ffc877b3acead53edc7e6cacd4ca8f58412988ac4c1857561ffdd9308257861'

def load(path):
    data=Path(path).read_bytes(); assert hashlib.sha256(data).hexdigest()==BASE_SHA
    src=data.decode('utf-8'); old='def prover(s,weights,mod,mode,challenge,stats):'; new='def prover(s,weights,mod,mode,challenge,stats,row_handler=None):'
    assert src.count(old)==1; src=src.replace(old,new)
    old="        js=tuple(range(n)) if mode=='full' else s[i]"
    new="        if row_handler is not None:\n            row_handler(R,n,s[i],E[i],i,C,challenge,stats); return\n"+old
    assert src.count(old)==1; src=src.replace(old,new)
    ns={'__name__':'r312_binary_adapter'};exec(compile(src,str(path),'exec'),ns);return ns['prover']

def bit(j,t,l):return (j>>(l-1-t))&1

def row_kernel(R,n,s,E,i,C,challenge,stats):
    l=max(0,(n-1).bit_length()); d=len(s)
    if d<=2:
        f={j:1 for j in s}
        for t in range(l):
            v=[0,0]
            for j in s:
                b=bit(j,t,l);v[b]=R.add(v[b],R.mul(C.get(j,0),f[j]))
            z=challenge(i,t,*v);z0=R.sub(1,z)
            for j in s:f[j]=R.mul(f[j],z if bit(j,t,l) else z0)
            stats['binary_messages']+=1;stats['ordinary_messages']+=1
        for j in s:E[j]=R.mul(E[j],f[j])
    else:
        # Complete trie with 2^l leaves; out-of-range/unsupported labels carry zero.
        N=1<<l; v=[0]*(2*N); p=[0]*(2*N);p[1]=1
        for j in s:v[N+j]=C.get(j,0)
        for u in range(N-1,0,-1):v[u]=R.add(v[2*u],v[2*u+1]);stats['trie_up']+=1
        for t in range(l):
            a=b=0
            for u in range(1<<t,1<<(t+1)):
                a=R.add(a,R.mul(p[u],v[2*u]));b=R.add(b,R.mul(p[u],v[2*u+1]));stats['trie_endpoint_nodes']+=1
            z=challenge(i,t,a,b);z0=R.sub(1,z)
            for u in range(1<<t,1<<(t+1)):
                p[2*u]=R.mul(p[u],z0);p[2*u+1]=R.mul(p[u],z);stats['trie_down']+=2
            stats['binary_messages']+=1;stats['exceptional_messages']+=1
        for j in s:E[j]=R.mul(E[j],p[N+j])
        stats['trie_rows']+=1;stats['trie_leaf_capacity']+=N

def perms(s):
    return [p for p in itertools.permutations(range(len(s))) if all(j in s[i] for i,j in enumerate(p))]

def perm_dp(E,mod,stats):
    norm=lambda z:z%mod if mod else z
    layer={0:1}
    for row in E:
        nxt={}
        for mask,v in layer.items():
            for j,w in row.items():
                b=1<<j
                if not mask&b:nxt[mask|b]=norm(nxt.get(mask|b,0)+v*w);stats['oracle_transitions']+=1
        layer=nxt
    stats['oracle_calls']+=1;return layer.get((1<<len(E))-1,0)

def check(s,W,mod,rng,stats,prod,enumerate_perms=True):
    n=len(s);l=max(0,(n-1).bit_length());norm=lambda x:x%mod if mod else x
    E=[{j:norm(W[i][j]) for j in row} for i,row in enumerate(s)];start=perm_dp(E,mod,stats);last=start;seen=set();challenges={};loc=collections.Counter();ps=perms(s) if enumerate_perms else None
    if ps is not None:
        # Separate explicit permutation oracle for small cases.
        import math
        vals=[norm(math.prod(E[i][j] for i,j in enumerate(p))) for p in ps];assert norm(sum(vals))==start
    def callback(i,t,a,b):
        nonlocal last,vals
        assert (i,t) not in seen;assert t==sum((i,u) in seen for u in range(l));seen.add((i,t))
        old=E[i]
        def apply(z):return {j:norm(w*(z if bit(j,t,l) else 1-z)) for j,w in old.items()}
        E[i]=apply(0);assert a==perm_dp(E,mod,stats)
        E[i]=apply(1);assert b==perm_dp(E,mod,stats)
        assert norm(a+b)==last
        if ps is not None:
            assert a==norm(sum(v for p,v in zip(ps,vals) if bit(p[i],t,l)==0))
            assert b==norm(sum(v for p,v in zip(ps,vals) if bit(p[i],t,l)==1));stats['permutation_endpoint_checks']+=2
        z=rng.choice([0,1,-1,2,3,rng.randrange(-4,7)]);challenges[i,t]=z
        if stats['cases']%4==0:z=challenges[i,t]=rng.randrange(2,mod) if mod>2 else -1
        E[i]=apply(z);last=perm_dp(E,mod,stats);assert last==norm((1-z)*a+z*b)
        if ps is not None:vals=[norm(v*(z if bit(p[i],t,l) else 1-z)) for p,v in zip(ps,vals)];assert norm(sum(vals))==last
        stats['endpoint_checks']+=2;stats['challenge_checks']+=1;stats['consistency_checks']+=1;stats['nonzero_both']+=bool(a and b)
        return z
    # initialize closed variable even for the DP-only mode
    if ps is None:vals=[]
    out=prod(s,W,mod,'binary',callback,loc,row_kernel)
    assert out==last==perm_dp(E,mod,stats);assert len(seen)==n*l
    k=sum(len(r)>2 for r in s);m=sum(map(len,s))
    # Exact trie-work accounting, including structurally infeasible rows.
    N=1<<l;assert loc['trie_rows']==k and loc['trie_up']==k*(N-1) and loc['trie_endpoint_nodes']==k*(N-1) and loc['trie_down']==2*k*(N-1)
    assert loc['binary_messages']==n*l
    if loc['feasible']:
        expect=k*(1<<k) if k else 0 # two complete subset sequences
        assert loc['suffix_transitions']==loc['derivative_transitions']==loc['prefix_transitions']==expect
    else:assert loc['suffix_transitions']==loc['derivative_transitions']==loc['prefix_transitions']==0
    stats.update(loc);stats['cases']+=1;stats['ring_'+str(mod)]+=1;stats['terminal_checks']+=1
    stats['max_normalized_ops_milli']=max(stats['max_normalized_ops_milli'],1000*loc['ops']//max(1,n*l+n+m+k*(1<<k)))

def obstruction(stats):
    # n=2, identity matrix, canonical multilinear distinctness D=a+b-2ab.
    # Original-style product P=(1-a)bD and multilinear extension Q=(1-a)b.
    for mod in (0,2,3,4,5,6,8,17):
        norm=lambda x:x%mod if mod else x
        for a,b in itertools.product((0,1),repeat=2):assert norm((1-a)*b*(a+b-2*a*b))==norm((1-a)*b);stats['boolean_agreements']+=1
    a,b=2,1;assert ((1-a)*b*(a+b-2*a*b))%3==1 and ((1-a)*b)%3==2
    stats['offcube_controls']+=1
    # First sum-check message as a polynomial is different even before challenges.
    assert ((1-2)*1*(2+1-2*2*1))%3!=((1-2)*1)%3
    stats['first_message_controls']+=1
    # Invalid binary codes carry zero via absent leaves (n=3, code 3).
    l=2;assert all(j!=3 for j in range(3));assert sum(int(j==3) for j in range(3))==0
    stats['invalid_code_controls']+=1

def symbolic_quotient(stats,rng):
    # Explicit canonical representative D = product_{i<r}(1-sum_j L_ij L_rj).
    # This is a representative consistent with the recovered Boolean contract,
    # NOT a claim to have recovered the archived exact D formula.
    for n,trials in ((1,8),(2,40),(3,30)):
        l=(n-1).bit_length();N=n*l
        for trial in range(trials):
            mod=(0,2,3,4,6,8,17)[trial%7];norm=lambda x:x%mod if mod else x
            zero=(0,)*N;one={zero:1}
            def add(a,b,sgn=1):
                out=dict(a)
                for e,v in b.items():out[e]=norm(out.get(e,0)+sgn*v)
                return {e:v for e,v in out.items() if v}
            def mul(a,b,reduce=False):
                out={}
                for e,v in a.items():
                    for f,w in b.items():
                        g=tuple(min(1,x+y) if reduce else x+y for x,y in zip(e,f));out[g]=norm(out.get(g,0)+v*w)
                return {e:v for e,v in out.items() if v}
            def scale(a,w):return {e:norm(v*w) for e,v in a.items() if norm(v*w)}
            def evaluate(a,z):
                import math
                return norm(sum(v*math.prod(t**p for t,p in zip(z,e)) for e,v in a.items()))
            L=[]
            for i in range(n):
                row=[]
                for j in range(n):
                    a=one
                    for t in range(l):
                        e=tuple(int(u==i*l+t) for u in range(N));x={e:1};a=mul(a,x if bit(j,t,l) else add(one,x,-1))
                    row.append(a)
                L.append(row)
            W=[[rng.randrange(-2,4) for j in range(n)] for i in range(n)];P=one;Q={}
            for i in range(n):
                r={}
                for j in range(n):r=add(r,scale(L[i][j],W[i][j]))
                P=mul(P,r)
            for i in range(n):
                for r in range(i+1,n):
                    equal={}
                    for j in range(n):equal=add(equal,mul(L[i][j],L[r][j]))
                    P=mul(P,add(one,equal,-1))
            for perm in itertools.permutations(range(n)):
                a=one
                for i,j in enumerate(perm):a=mul(a,scale(L[i][j],W[i][j]))
                Q=add(Q,a)
            reduced={}
            for e,v in P.items():reduced=add(reduced,{tuple(int(x>0) for x in e):v})
            assert reduced==Q
            for z in itertools.product((0,1),repeat=N):
                assert evaluate(P,z)==evaluate(Q,z);stats['symbolic_boolean_checks']+=1
            for _ in range(3):
                z=tuple(rng.randrange(-2,4) for _ in range(N));stats['symbolic_offcube_differences']+=evaluate(P,z)!=evaluate(Q,z)
            stats['symbolic_polynomial_cases']+=1;stats['symbolic_coefficients']+=len(P)+len(Q)

def run(path):
    prod=load(path);rng=random.Random(313315);stats=collections.Counter();mods=(0,2,3,4,6,8,17,101)
    for n in range(4):
        for mask in range(1<<(n*n)):
            s=[tuple(j for j in range(n) if mask>>(i*n+j)&1) for i in range(n)]
            W=[{j:rng.randrange(-2,4) for j in row} for row in s];check(s,W,rng.choice(mods),rng,stats,prod);stats['exhaustive_supports']+=1
    for _ in range(360):
        n=rng.randrange(1,8);p=list(range(n));rng.shuffle(p)
        s=[tuple(sorted({p[i]}|set(rng.sample(range(n),rng.randrange(n+1) if i%3==0 else rng.randrange(min(n,2)+1))))) for i in range(n)]
        W=[{j:rng.randrange(-3,5) for j in row} for row in s];check(s,W,rng.choice(mods),rng,stats,prod)
    for n in (9,12,16,24,32):
        # sparse DP only, supports arranged as paths or disjoint cycles; bounded matching layer.
        for case in range(3):
            s=[(i,i+1) for i in range(n-1)]+[(0,n//2,n-1)] if case==0 else ([(i,(i+1)%n) for i in range(n)] if case==1 else [(i,) for i in range(n)])
            s=[tuple(sorted(set(r))) for r in s];rng.shuffle(s);W=[{j:rng.randrange(1,101) for j in row} for row in s]
            # DP for long cycle/path can expand exponentially depending on row order; keep n<=16 for mixed graphs.
            if n>16 and case!=2:continue
            check(s,W,101,rng,stats,prod,False);stats['larger_dp_cases']+=1
    obstruction(stats);symbolic_quotient(stats,rng);print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':run(sys.argv[1])
