#!/usr/bin/env python3
"""Independent exact N[w] coefficient and structural-scope checks for R325/R336."""
import collections, importlib.util, itertools, json, random, sys
from pathlib import Path
sys.dont_write_bytecode=True

def load(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m

def check(A,B,ao,bo,a0,b0,fa,fb,d,prior,shallow,st):
    m=len(ao);old,root,_,meta,*_=prior.compile_circuit(A,B,ao,bo,a0,b0,fa,fb,d)
    N=2+2*m+meta['forward'];c=shallow.DAG(2*m);c.g=old.g[:N];c.h=old.dep[:N];g,_=c.adjoint(root);L=len(c.g)
    # Full emitted coordinate-tangent circuits; no values or modular evaluation.
    J=[]
    for i in range(2*m):
        t=c.tangent(L,[int(j==i) for j in range(2*m)])
        J.append([t[j] for j in g])
    outputs=[root]+g+[x for row in J for x in row]
    needed=set(outputs)
    for i in range(len(c.g)-1,-1,-1):
        if i in needed:
            op,a,b=c.g[i]
            if op in ('+','*'):needed.update((a,b))
    scope=[];polys={}
    # Check syntactic variable-block disjointness even if one operand is formally zero.
    for i,(op,a,b) in enumerate(c.g):
        if op=='c':s=0
        elif op=='v':s=1<<(a//2)
        else:
            s=scope[a]|scope[b]
            if op=='*':
                assert scope[a]&scope[b]==0,(m,d,i,'scope overlap')
                st['syntactic_products']+=1
        scope.append(s)
        if i not in needed:continue
        if op=='c':p={0:1} if a else {}
        elif op=='v':p={1<<a:1}
        elif op=='+':
            p=collections.Counter(polys[a]);p.update(polys[b]);p=dict(p)
        else:
            p=collections.Counter()
            for x,v in polys[a].items():
                for y,w in polys[b].items():
                    # Scope check already covers two weights from the same block.
                    assert not x&y
                    p[x|y]+=v*w;st['exact_monomial_products']+=1
            p=dict(p)
        polys[i]=p;st['symbolic_gates']+=1;st['intermediate_monomials']+=len(p)
    # Independent deterministic state-machine oracle on all assignments, not using reset decomposition.
    expected=[collections.Counter() for _ in outputs]
    for bits in itertools.product((0,1),repeat=m):
        st['assignments']+=1
        a=a0;b=b0
        for x in ao:a=A[x][bits[x]][a]
        for x in bo:b=B[x][bits[x]][b]
        if a not in fa or b not in fb:continue
        st['accepted']+=1;inds=[2*i+v for i,v in enumerate(bits)];mask=sum(1<<i for i in inds)
        expected[0][mask]+=1
        for i in inds:
            expected[1+i][mask^(1<<i)]+=1
            for j in inds:
                if i!=j:expected[1+2*m+i*(2*m)+j][mask^(1<<i)^(1<<j)]+=1
    for k,i in enumerate(outputs):
        assert polys[i]==expected[k],(m,d,k,polys[i],expected[k]);assert all(v==1 for v in polys[i].values())
        st['exact_output_polynomials']+=1;st['output_nonzero_coefficients']+=len(polys[i])
    st['instances']+=1;st['emitted_gates']+=len(c.g);st['max_variables']=max(st['max_variables'],m)

def run():
    prior=load('prior',sys.argv[1]);shallow=load('shallow',sys.argv[2]);rng=random.Random(336333);st=collections.Counter();maps=list(itertools.product((0,1),repeat=2));perms=[(0,1),(1,0)]
    # Exhaust both first-program bit transitions at a single layer, both initial states;
    # second program varied independently, accepting sets include empty and full sets.
    for pair in itertools.product(maps,repeat=2):
        for a0 in (0,1):
            check([pair],[[rng.choice(maps),rng.choice(maps)]],[0],[0],a0,rng.randrange(2),{rng.randrange(2)},{rng.randrange(2)},2,prior,shallow,st)
    for trial in range(96):
        m=2+trial%5;d=1+trial%3;ao=list(range(m));bo=ao[:];rng.shuffle(ao);rng.shuffle(bo)
        if trial%8==0:
            # Dense output (all assignments accepted), still arbitrary reset patterns.
            A=[[rng.choice(maps) for _ in range(2)] for _ in ao];B=[[tuple(rng.randrange(d) for _ in range(d)) for _ in range(2)] for _ in ao];fa={0,1};fb=set(range(d))
        else:
            A=[[rng.choice(maps if rng.random()<[0,.25,1][trial%3] else perms) for _ in range(2)] for _ in ao];B=[[tuple(rng.randrange(d) for _ in range(d)) for _ in range(2)] for _ in ao];fa={i for i in range(2) if rng.randrange(2)};fb={i for i in range(d) if rng.randrange(2)}
        check(A,B,ao,bo,rng.randrange(2),rng.randrange(d),fa,fb,d,prior,shallow,st)
    # Adversarial control: x+x has coefficient 2 despite identical Boolean support.
    assert dict(collections.Counter({1:1})+collections.Counter({1:1}))!={1:1}
    st['negative_controls']=1
    print(json.dumps(dict(sorted(st.items())),sort_keys=True))
if __name__=='__main__':run()
