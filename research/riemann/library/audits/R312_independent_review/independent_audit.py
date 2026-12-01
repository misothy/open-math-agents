#!/usr/bin/env python3
"""Independent permanent-oracle stress test for R312. No graph decomposition in oracle."""
import collections, importlib.util, itertools, json, random, sys
from pathlib import Path

def load(p):
    spec=importlib.util.spec_from_file_location('r312',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def permanent(rows,mod,stats):
    # General subset matching DP, independently recomputed from the effective rows.
    layer={0:1};stats['oracle_calls']+=1
    for row in rows:
        nxt={}
        for mask,v in layer.items():
            for j,w in row.items():
                b=1<<j
                if not mask&b:
                    p=mask|b;nxt[p]=(nxt.get(p,0)+v*w)%mod;stats['oracle_transitions']+=1
        layer=nxt
    return layer.get((1<<len(rows))-1,0)

def cases(rng):
    for n in (4,6,8,10,12):
        yield [tuple(sorted({0,i})) for i in range(1,n)]+[tuple(range(n))] # star
        yield [(i,i+1) for i in range(n-1)]+[(0,n//2,n-1)] # path
        yield [(i,(i+1)%n) for i in range(n)] # cycle, arbitrary order
        yield [(i,) for i in range(n)] # forced
        if n>=6:
            yield [(0,1),(0,1)]+[(i,i+1) for i in range(2,n-1)]+[(2,n//2,n-1)] # parallel + tree
            yield [(i,i+1) for i in range(0,n-3)]+[tuple(range(n))]*3 # three trees incl isolated
    for _ in range(24):
        n=rng.randrange(4,11);p=list(range(n));rng.shuffle(p)
        yield [tuple(sorted({p[i]}|set(rng.sample(range(n),rng.randrange(min(n,4)+1))))) for i in range(n)]
    yield [(0,),(0,), (1,2)] # structurally infeasible

def run(production):
    rng=random.Random(3132026);stats=collections.Counter();R=load(production)
    for ix,s0 in enumerate(cases(rng)):
        n=len(s0);s=[tuple(sorted(set(r))) for r in s0];rng.shuffle(s)
        mod=(1009,101,17,8,6)[ix%5]
        # For odd prime runs avoid challenges 0 and 1 throughout; zero weights in separate runs.
        W=[{j:rng.randrange(1,mod) if ix%3 else rng.randrange(mod) for j in row} for row in s]
        t={(i,j):rng.randrange(2,mod) for i in range(n) for j in range(n)}
        vals={};orders={}
        for mode in ('full','sparse'):
            E=[dict(row) for row in W];seen=[];loc=collections.Counter();start=permanent(E,mod,stats)
            def challenge(i,j,a,b):
                assert (i,j) not in seen;seen.append((i,j));old=E[i]
                def assign(z):return {c:(v*(z if c==j else 1-z))%mod for c,v in old.items()}
                E[i]=assign(0);a0=permanent(E,mod,stats)
                E[i]=assign(1);b0=permanent(E,mod,stats)
                assert (a,b)==(a0,b0),(ix,mode,i,j,a,b,a0,b0)
                if a and b:stats['both_endpoints_nonzero']+=1
                if j not in old:assert b==0;stats['unsupported_checks']+=1
                z=t[i,j];E[i]=assign(z);actual=permanent(E,mod,stats)
                assert actual==((1-z)*a+z*b)%mod
                stats['endpoint_checks']+=2;stats['nonboolean_checks']+=1
                return z
            out=R.prover(s,W,mod,mode,challenge,loc)
            assert out==permanent(E,mod,stats);stats['terminal_checks']+=1
            assert len(seen)==(n*n if mode=='full' else sum(map(len,s)))
            vals[mode]=out;orders[mode]=seen;stats['transcripts']+=1;stats['mod_'+str(mod)]+=1
            stats['nonzero_initial']+=bool(start);stats['nonzero_terminal']+=bool(out)
        factor=1
        for i,j in itertools.product(range(n),repeat=2):
            if j not in W[i]:factor=factor*(1-t[i,j])%mod
        assert vals['full']==vals['sparse']*factor%mod
        assert [p for p in orders['full'] if p[1] in W[p[0]]]==orders['sparse']
        stats['full_sparse_checks']+=1;stats['matrices']+=1
    assert stats['both_endpoints_nonzero']>0 and stats['nonzero_terminal']>0
    return dict(sorted(stats.items()))
if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1])),sort_keys=True))
