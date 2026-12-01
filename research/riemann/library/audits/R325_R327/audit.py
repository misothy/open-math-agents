#!/usr/bin/env python3
"""Explicit persistent arithmetic circuit, independent enumeration and adjoint audit."""
import collections, itertools, json, math, random

class Circuit:
    def __init__(self,m):
        self.g=[('c',0,0),('c',1,0)]+[('v',i,0) for i in range(2*m)]
        self.dep=[0]*len(self.g); self.scope=[0,0]+[1<<(i//2) for i in range(2*m)]
        self.m=m
    def gate(self,op,a,b):
        if op=='*': assert not (self.scope[a]&self.scope[b]), ('not set multilinear',a,b)
        q=len(self.g);self.g.append((op,a,b));self.dep.append(1+max(self.dep[a],self.dep[b]));self.scope.append(self.scope[a]|self.scope[b]);return q
    def sum(self,terms):
        terms=list(terms)
        if not terms:return 0
        while len(terms)>1:
            terms=[self.gate('+',terms[i],terms[i+1]) if i+1<len(terms) else terms[i] for i in range(0,len(terms),2)]
        return terms[0]
    def evaluate(self,w,kind):
        if kind=='bool': plus=lambda a,b:a or b;mul=lambda a,b:a and b;z,o=False,True
        elif kind=='trop': plus=min;mul=lambda a,b:a+b;z,o=math.inf,0
        elif kind==0:plus=lambda a,b:a+b;mul=lambda a,b:a*b;z,o=0,1
        else:plus=lambda a,b:(a+b)%kind;mul=lambda a,b:(a*b)%kind;z,o=0,1
        v=[]
        for op,a,b in self.g:
            v.append((o if a else z) if op=='c' else w[a] if op=='v' else plus(v[a],v[b]) if op=='+' else mul(v[a],v[b]))
        return v
    def adjoint(self,root):
        n=len(self.g);contrib=[[] for _ in range(n)];contrib[root]=[1];adj=[0]*n
        for i in range(n-1,-1,-1):
            if not contrib[i]:continue
            v=adj[i]=self.sum(contrib[i]);op,a,b=self.g[i]
            if op=='+':contrib[a].append(v);contrib[b].append(v)
            elif op=='*':contrib[a].append(self.gate('*',v,b));contrib[b].append(self.gate('*',v,a))
        return adj[2:2+2*self.m]

def compile_circuit(A,B,ao,bo,a0,b0,fa,fb,d):
    m=len(ao);D=2*d;c=Circuit(m);P=1<<max(0,(max(1,m)-1).bit_length());h=P.bit_length()-1
    def matmul(X,Y):
        stats['matrix_products']+=1
        return [[c.sum(c.gate('*',X[i][k],Y[k][j]) for k in range(D)) for j in range(D)] for i in range(D)]
    def leaf(x,mode):
        M=[[[] for _ in range(D)] for _ in range(D)]
        for s in range(d):
            for p in (0,1):
                for bit in (0,1):
                    f=A[x][bit];reset=f[0]==f[1]
                    if mode=='after' and reset or mode=='pivot' and not reset:continue
                    flip=0 if mode=='before' else (f[0]^a0 if mode=='pivot' else f[0])
                    t=B[x][bit][s];M[2*s+p][2*t+(p^flip)].append(2+2*x+bit)
        return [[c.sum(v) for v in row] for row in M]
    stats=collections.Counter();L={x:{mode:leaf(x,mode) for mode in ('before','pivot','after')} for x in ao}
    leaf_gates=len(c.g)-(2+2*m)
    identity=[[int(i==j) for j in range(D)] for i in range(D)]
    pos={x:i for i,x in enumerate(bo)}
    def build(lo,hi):
        if hi-lo==1:return (None,None,L[bo[lo]]['after'] if lo<m else identity)
        mid=(lo+hi)//2;l=build(lo,mid);r=build(mid,hi);return (l,r,matmul(l[2],r[2]))
    def change(node,lo,hi,changes):
        if not changes:return node
        if hi-lo==1:return (None,None,changes[lo])
        mid=(lo+hi)//2;l=change(node[0],lo,mid,{i:M for i,M in changes.items() if i<mid});r=change(node[1],mid,hi,{i:M for i,M in changes.items() if i>=mid});return(l,r,matmul(l[2],r[2]))
    root=build(0,P);roots=[root];previous=-1;expected=P-1;batches=[]
    for i,x in enumerate(ao):
        if all(f[0]!=f[1] for f in A[x]):continue
        start=max(0,previous);changes={pos[ao[j]]:L[ao[j]]['before'] for j in range(start,i)};changes[pos[x]]=L[x]['pivot']
        expected+=sum(len({j>>level for j in changes}) for level in range(1,h+1));batches.append(len(changes));root=change(root,0,P,changes);roots.append(root);previous=i
    ends=[2*s+p for s in fb for p in fa];start=2*b0+a0
    terms=[r[2][start][j] for r in roots for j in ends];out=c.sum(terms);forward=len(c.g)-(2+2*m);depth=c.dep[out]
    assert stats['matrix_products']==expected
    assert sum(batches)<=m+len(batches)
    assert expected<= (P-1)+(sum(batches)*(max(1,len(batches))-1).bit_length()+P if batches else 0)
    assert forward==leaf_gates+expected*(D**3+D*D*(D-1))+max(0,len(terms)-1)
    assert depth<=1+h*(1+(D-1).bit_length())+(max(1,len(terms))-1).bit_length()
    assert leaf_gates<=3*m*D
    grads=c.adjoint(out);added=len(c.g)-(2+2*m)-forward
    assert added<=4*forward
    assert all(not c.scope[q]&(1<<(i//2)) for i,q in enumerate(grads))
    assert max([c.dep[q] for q in grads]+[depth])<=depth+(depth+1)*(2+(2*forward+1).bit_length())
    return c,out,grads,dict(products=expected,forward=forward,reverse=added,depth=depth,adj_depth=max([c.dep[q] for q in grads]+[0]),batches=len(batches),changes=sum(batches)),roots,ends,start

def run_bp(T,order,start,bits):
    for x in order:start=T[x][bits[x]][start]
    return start

def oracle(A,B,ao,bo,a0,b0,fa,fb,weights,kind):
    m=len(ao)
    if kind=='bool':add=lambda a,b:a or b;mul=lambda a,b:a and b;z,o=False,True
    elif kind=='trop':add=min;mul=lambda a,b:a+b;z,o=math.inf,0
    elif kind==0:add=lambda a,b:a+b;mul=lambda a,b:a*b;z,o=0,1
    else:add=lambda a,b:(a+b)%kind;mul=lambda a,b:(a*b)%kind;z,o=0,1
    total=z;grad=[z]*(2*m);cases=collections.Counter();accepted=[]
    for bits in itertools.product((0,1),repeat=m):
        if run_bp(A,ao,a0,bits) not in fa or run_bp(B,bo,b0,bits) not in fb:continue
        idx=[2*i+b for i,b in enumerate(bits)];resets=[i for i,x in enumerate(ao) if A[x][bits[x]][0]==A[x][bits[x]][1]];last=max(resets,default=-1)
        accepted.append((bits,last))
        def product(xs):
            v=o
            for i in xs:v=mul(v,weights[i])
            return v
        val=product(idx);total=add(total,val);cases[last]=add(cases.get(last,z),val)
        for i in idx:grad[i]=add(grad[i],product(j for j in idx if j//2!=i//2))
    return total,grad,cases,accepted,z,add

def run():
    rng=random.Random(325327);stats=collections.Counter();maps=list(itertools.product((0,1),repeat=2));perms=[(0,1),(1,0)]
    def check(A,B,ao,bo,a0,b0,fa,fb,d,kinds):
        m=len(ao);c,o,g,st,roots,ends,start=compile_circuit(A,B,ao,bo,a0,b0,fa,fb,d);stats['instances']+=1
        for k,v in st.items():stats[k]+=v
        stats['max_depth']=max(stats['max_depth'],st['depth']);stats['max_adjoint_depth']=max(stats['max_adjoint_depth'],st['adj_depth'])
        pivots=[-1]+[i for i,x in enumerate(ao) if any(f[0]==f[1] for f in A[x])]
        for kind in kinds:
            if kind=='bool':w=[bool(rng.getrandbits(1)) for _ in range(2*m)]
            elif kind=='trop':w=[rng.randrange(8) if rng.random()>.1 else math.inf for _ in range(2*m)]
            elif kind==0:w=[rng.randrange(-3,4) for _ in range(2*m)]
            else:w=[rng.randrange(kind) for _ in range(2*m)]
            expected,gg,cases,accepted,z,add=oracle(A,B,ao,bo,a0,b0,fa,fb,w,kind);v=c.evaluate(w,kind)
            assert v[o]==expected;assert [v[x] for x in g]==gg
            stats['weight_evaluations']+=1;stats['marginals']+=len(g);stats['assignments']+=2**m;stats['accepted']+=len(accepted);stats['kind_'+str(kind)]+=1
            for r,pivot in zip(roots,pivots):
                ans=z
                for j in ends:ans=add(ans,v[r[2][start][j]])
                assert ans==cases.get(pivot,z);stats['reset_case_comparisons']+=1
        # All Boolean assignments as one-hot weights: exact polynomial coefficients and disjointness.
        if m<=3:
            for bits in itertools.product((0,1),repeat=m):
                w=[int((i%2)==bits[i//2]) for i in range(2*m)]
                v=c.evaluate(w,0);want=int(run_bp(A,ao,a0,bits) in fa and run_bp(B,bo,b0,bits) in fb);assert v[o]==want
                hits=0
                for r in roots:hits+=sum(v[r[2][start][j]] for j in ends)
                assert hits==want;stats['coefficient_checks']+=1
    # Exhaust all width-two two-layer transition pairs; vary the second order and initial/final states.
    for pair in itertools.product(itertools.product(maps,repeat=2),repeat=2):
        A=list(pair);B=[[tuple(rng.randrange(2) for _ in range(2)) for _ in range(2)] for _ in range(2)]
        check(A,B,[0,1],([0,1] if rng.randrange(2) else [1,0]),rng.randrange(2),rng.randrange(2),{rng.randrange(2)},{rng.randrange(2)},2,[0,2])
    for trial in range(140):
        m=rng.randrange(0,10);d=rng.randrange(1,5);ao=list(range(m));bo=ao[:];rng.shuffle(ao);rng.shuffle(bo)
        prob=[0,.05,.25,.5,1][trial%5];A=[[rng.choice(maps if rng.random()<prob else perms) for _ in range(2)] for _ in range(m)];B=[[tuple(rng.randrange(d) for _ in range(d)) for _ in range(2)] for _ in range(m)]
        fa={i for i in range(2) if rng.randrange(2)};fb={i for i in range(d) if rng.randrange(2)}
        check(A,B,ao,bo,rng.randrange(2),rng.randrange(d),fa,fb,d,[0,4,7,'bool','trop'])
    # Sparse-reset scale controls: one reset-capable layer vs all layers, explicit emitted circuits.
    for m in (16,32,64,128,256):
        for r in (0,1,2,m):
            ao=list(range(m));bo=ao[:];rng.shuffle(bo);reset=set(rng.sample(ao,r));A=[[(0,1),(0,0) if x in reset else (1,0)] for x in ao];B=[[(0,),(0,)] for x in ao]
            c,o,g,st,_,_,_=compile_circuit(A,B,ao,bo,0,0,{0,1},{0},1);w=[1,1]*m;v=c.evaluate(w,0)
            assert v[o]==2**m and all(v[q]==2**(m-1) for q in g);stats['scale_cases']+=1;stats['scale_marginals']+=len(g);stats['scale_max_n']=m
            if r==0:assert st['products']==m-1
            if r==1:assert st['products']<=2*(m-1)
            stats['scale_matrix_products']+=st['products']
    # Negative control: omitting the pivot correction a0 xor reset output fails when a0=1.
    A=[[(0,0),(0,0)]];B=[[(0,),(0,)]];c,o,g,_,_,_,_=compile_circuit(A,B,[0],[0],1,0,{0},{0},1)
    assert c.evaluate([1,1],0)[o]==2
    wrong=sum(int((1^A[0][b][0])==0) for b in (0,1));assert wrong==0;stats['negative_controls']+=1
    print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':run()
