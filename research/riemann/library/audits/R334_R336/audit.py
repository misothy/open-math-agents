#!/usr/bin/env python3
"""Depth-preserving adjoints and pair marginals; independent OBDD oracle."""
import collections, itertools, json, math, random, importlib.util, sys
from pathlib import Path

def load_prior():
    p=Path(__file__).resolve().parent.parent/'riemann_r325_r327'/'audit.py'
    if len(sys.argv)>1:p=Path(sys.argv[1])
    spec=importlib.util.spec_from_file_location('prior',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

class DAG:
    def __init__(self,n):
        self.g=[('c',0,0),('c',1,0)]+[('v',i,0) for i in range(n)];self.h=[0]*len(self.g);self.n=n
    def gate(self,o,a,b):
        i=len(self.g);self.g.append((o,a,b));self.h.append(1+max(self.h[a],self.h[b]));return i
    def evaluate(self,w,kind):
        if kind=='bool': plus=lambda a,b:a or b;mul=lambda a,b:a and b;z,o=False,True
        elif kind=='trop':plus=min;mul=lambda a,b:a+b;z,o=math.inf,0
        elif kind:plus=lambda a,b:(a+b)%kind;mul=lambda a,b:a*b%kind;z,o=0,1
        else:plus=lambda a,b:a+b;mul=lambda a,b:a*b;z,o=0,1
        v=[]
        for op,a,b in self.g:v.append((o if a else z) if op=='c' else w[a] if op=='v' else plus(v[a],v[b]) if op=='+' else mul(v[a],v[b]))
        return v,plus,mul,z,o
    def weighted_sum(self,terms):
        if not terms:return 0
        total=sum(w for _,w in terms)
        leaves=sorted((( ( (total+w-1)//w-1).bit_length(), i, a) for i,(a,w) in enumerate(terms)))
        # Canonical binary prefix code; length ceil(log2(total/weight)); unary nodes contracted.
        tree={};code=0;last=0
        for length,i,a in leaves:
            code<<=length-last;assert code<(1<<length)
            node=tree
            for j in range(length-1,-1,-1):
                assert 'leaf' not in node
                node=node.setdefault((code>>j)&1,{})
            assert not node;node['leaf']=a;code+=1;last=length
        def emit(node):
            if 'leaf' in node:return node['leaf']
            ch=[emit(v) for v in node.values()]
            return ch[0] if len(ch)==1 else self.gate('+',*ch)
        start=len(self.g);v=emit(tree);assert len(self.g)-start==len(terms)-1
        assert self.h[v]<=max(self.h[a]+ell for ell,_,a in leaves)
        return v
    def adjoint(self,root):
        N=len(self.g);H=self.h[root];P=[0]*N;P[root]=1
        for i in range(N-1,-1,-1):
            op,a,b=self.g[i]
            if P[i] and op in '+*':P[a]+=P[i];P[b]+=P[i]
        assert max(P)<=2**H
        C=[[] for _ in range(N)];C[root]=[(1,1)];A=[0]*N
        for i in range(N-1,-1,-1):
            if not C[i]:continue
            assert sum(p for _,p in C[i])==P[i]
            v=A[i]=self.weighted_sum(C[i]);op,a,b=self.g[i]
            if op=='+':C[a].append((v,P[i]));C[b].append((v,P[i]))
            if op=='*':C[a].append((self.gate('*',v,b),P[i]));C[b].append((self.gate('*',v,a),P[i]))
        assert len(self.g)-N<=4*(N-self.n-2)
        assert max(self.h[A[i]] for i in range(N))<=4*H
        return A[2:2+self.n],max(P)
    def tangent(self,N,seeds):
        # Forward dual lift on fixed original prefix; use shared original scalar gates.
        assert len(seeds)==self.n
        T=[];start=len(self.g)
        for op,a,b in self.g[:N]:
            if op=='c':t=0
            elif op=='v':t=seeds[a]
            elif op=='+':t=self.gate('+',T[a],T[b])
            else:t=self.gate('+',self.gate('*',T[a],b),self.gate('*',a,T[b]))
            T.append(t)
        assert len(self.g)-start<=3*sum(op in '+*' for op,_,_ in self.g[:N]);assert all(self.h[t]<=2*self.h[i]+max([self.h[s] for s in seeds]+[0]) for i,t in enumerate(T))
        return T

def run():
    prior=load_prior();rng=random.Random(334336);st=collections.Counter();maps=list(itertools.product((0,1),repeat=2));perms=[(0,1),(1,0)]
    # Small arbitrary circuits: independent exact symbolic coefficients, repeated wires.
    for _ in range(100):
        c=DAG(3); polys=[{}, {(0,0,0):1}]+[{tuple(int(i==j) for i in range(3)):1} for j in range(3)]
        for step in range(12):
            a,b=(rng.randrange(len(c.g)) for _ in range(2));op=rng.choice('+*');c.gate(op,a,b);p=collections.Counter()
            if op=='+':p.update(polys[a]);p.update(polys[b])
            else:
                for x,v in polys[a].items():
                    for y,w in polys[b].items():p[tuple(i+j for i,j in zip(x,y))]+=v*w
            polys.append(dict(p))
        root=len(c.g)-1;N=len(c.g);H=c.h[root];grad,P=c.adjoint(root);L=len(c.g);T=[c.tangent(L,[int(j==i) for j in range(3)]) for i in range(3)]
        weights=[rng.randrange(7) for _ in range(3)];v,*_=c.evaluate(weights,7)
        def derive(ids):
            ans=0
            for x,k in polys[root].items():
                ex=list(x);coeff=k
                for i in ids:coeff*=ex[i];ex[i]-=1
                if coeff:ans+=coeff*math.prod(pow(w,e,7) for w,e in zip(weights,ex))
            return ans%7
        assert v[root]==derive([])
        for i,j in itertools.product(range(3),repeat=2):assert v[grad[j]]==derive([j]);assert v[T[i][grad[j]]]==derive([i,j]);st['generic_second_derivatives']+=1
        st['generic_cases']+=1;st['generic_max_paths']=max(st['generic_max_paths'],P)
    for trial in range(105):
        m=rng.randrange(1,8);d=rng.randrange(1,4);ao=list(range(m));bo=ao[:];rng.shuffle(ao);rng.shuffle(bo)
        A=[[rng.choice(maps if rng.random()<[0,.25,1][trial%3] else perms) for _ in range(2)] for _ in ao];B=[[tuple(rng.randrange(d) for _ in range(d)) for _ in range(2)] for _ in ao]
        a0=rng.randrange(2);b0=rng.randrange(d);fa={i for i in range(2) if rng.randrange(2)};fb={i for i in range(d) if rng.randrange(2)}
        old,root,og,meta,*_=prior.compile_circuit(A,B,ao,bo,a0,b0,fa,fb,d);N=2+2*m+meta['forward'];c=DAG(2*m);c.g=old.g[:N];c.h=old.dep[:N];H=c.h[root];g,P=c.adjoint(root);L=len(c.g);T=[c.tangent(L,[int(i==j) for j in range(2*m)]) for i in range(2*m)];J=[[T[i][g[j]] for j in range(2*m)] for i in range(2*m)]
        assert max(c.h[z] for row in J for z in row)<=8*H;assert len(c.g)-L<=3*(2*m)*(L-2-2*m)
        st['obdd_cases']+=1;st['forward_gates']+=N-2-2*m;st['adjoint_gates']+=L-N;st['pair_gates']+=len(c.g)-L;st['max_forward_depth']=max(st['max_forward_depth'],H);st['max_adjoint_depth']=max(st['max_adjoint_depth'],max(c.h[z] for z in g));st['max_pair_depth']=max(st['max_pair_depth'],max(c.h[z] for row in J for z in row));st['max_old_adjoint_depth']=max(st['max_old_adjoint_depth'],max(old.dep[z] for z in og))
        for kind in (0,4,'bool','trop'):
            w=[rng.randrange(-2,4) if kind==0 else rng.randrange(4) if kind==4 else bool(rng.randrange(2)) if kind=='bool' else rng.choice([0,1,2,math.inf]) for _ in range(2*m)]
            v,plus,mul,z,o=c.evaluate(w,kind);total=z;first=[z]*len(w);pair=[[z]*len(w) for _ in w];dirvec=[rng.choice([z,o]) for _ in w]
            for bits in itertools.product((0,1),repeat=m):
                st['assignment_iterations']+=1
                if prior.run_bp(A,ao,a0,bits) not in fa or prior.run_bp(B,bo,b0,bits) not in fb:continue
                idx=[2*i+b for i,b in enumerate(bits)]
                def product(exclude):
                    out=o
                    for t in idx:
                        if t not in exclude:out=mul(out,w[t])
                    return out
                total=plus(total,product(()))
                for i in idx:
                    first[i]=plus(first[i],product((i,)))
                    for j in idx:
                        if i!=j:pair[i][j]=plus(pair[i][j],product((i,j)))
            assert v[root]==total;assert [v[x] for x in g]==first
            assert [[v[x] for x in row] for row in J]==pair
            # Directional Hessian-vector from direct dual evaluation of shallow adjoint circuit.
            vd=[]
            for op,a,b in c.g[:L]:
                if op=='c':p=(o if a else z,z)
                elif op=='v':p=(w[a],dirvec[a])
                else:
                    x,dx=vd[a];y,dy=vd[b];p=(plus(x,y),plus(dx,dy)) if op=='+' else (mul(x,y),plus(mul(dx,y),mul(x,dy)))
                vd.append(p)
            for j in range(len(w)):
                want=z
                for i in range(len(w)):want=plus(want,mul(dirvec[i],pair[i][j]))
                assert vd[g[j]]==(first[j],want)
            st['weighted_evaluations']+=1;st['first_marginals']+=len(w);st['pair_marginals']+=len(w)**2;st['directional_marginals']+=len(w)
    # High fan-out repeated-wire control; exact derivative multiplicity over N.
    c=DAG(1);root=2
    for _ in range(20):root=c.gate('+',root,root)
    grad,P=c.adjoint(root);v,*_=c.evaluate([3],0);assert P==2**20 and v[grad[0]]==2**20;st['high_fanout_paths']=P
    print(json.dumps(dict(sorted(st.items())),sort_keys=True))
if __name__=='__main__':run()
