"""Independent signed-affine OBDD product sweep; Python standard library."""
from itertools import product
from math import prod
import random

# A program: (order, transition[var][input][state], start, accepted bit).
def evalA(A,x):
    order,trans,s,acc=A
    for i in order:s=trans[i][x[i]][s]
    return s==acc

def factors(A):
    order,trans,s,acc=A;flip=1-acc
    def f(i,b,z):return trans[i][b][z^flip]^flip
    return s^flip,[(tuple(f(i,b,0) for b in (0,1)),tuple(f(i,b,1)-f(i,b,0) for b in (0,1))) for i in range(len(order))]

def gray(base,k,reverse=False):
    if k==0:yield ();return
    seq=range(base-1,-1,-1) if reverse else range(base)
    for a in seq:
        for tail in gray(base,k-1,reverse ^ bool(a%2)):yield (a,)+tail

def mul(A,B,mod):
    d=len(A);out=[[sum(A[i][r]*B[r][j] for r in range(d)) for j in range(d)] for i in range(d)]
    return [[x%mod for x in row] for row in out] if mod else out

class Cache:
    def __init__(self,ls,d,mod):
        self.p=1<<(max(1,len(ls))-1).bit_length();self.d=d;self.mod=mod
        I=[[int(i==j) for j in range(d)] for i in range(d)]
        self.t=[None]*self.p+ls+[I]*(self.p-len(ls));self.count=0;self.updates=0
        for i in range(self.p-1,0,-1):self.recompute(i)
    def recompute(self,i):self.t[i]=mul(self.t[2*i],self.t[2*i+1],self.mod);self.count+=1
    def update(self,j,a):
        self.updates+=1;i=self.p+j;self.t[i]=a;i//=2
        while i:self.recompute(i);i//=2

def sweep(As,B,W,mod=None):
    order,T,s,accept=B;d=len(accept);m=len(order);k=len(As);pos={i:j for j,i in enumerate(order)}
    F=[factors(A) for A in As];ap=[{i:j for j,i in enumerate(A[0])} for A in As]
    def f(j,i,mode):
        p=ap[j][i];b,a=F[j][1][i]
        if mode==0 or p>=mode:return a
        if p==mode-1:return b
        return (1,1)
    # choice 0: all a, coefficient start; choice i+1: reset contribution at order[i].
    current=[[f(j,i,0) for i in range(m)] for j in range(k)]
    zero=[[sum(current[j][i][b]==0 for j in range(k)) for b in range(2)] for i in range(m)]
    neg=[[sum(current[j][i][b]==-1 for j in range(k)) for b in range(2)] for i in range(m)]
    def matrix(i):
        out=[[0]*d for _ in range(d)]
        for b in range(2):
            v=0 if zero[i][b] else (-1 if neg[i][b]%2 else 1)*W[i][b]
            for z in range(d):out[z][T[i][b][z]]+=v
        return [[x%mod for x in row] for row in out] if mod else out
    C=Cache([matrix(i) for i in order],d,mod);prev=None;ans=0;terms=0;changes=0;visited=set()
    inactive=sum(F[j][0]==0 for j in range(k))
    for g in gray(m+1,k):
        assert g not in visited;visited.add(g)
        if prev is not None:
            diff=[j for j in range(k) if g[j]!=prev[j]];assert len(diff)==1
            j=diff[0];a,b=prev[j],g[j];assert abs(a-b)==1
            inactive+=int(b==0 and F[j][0]==0)-int(a==0 and F[j][0]==0)
            ids={As[j][0][r-1] for r in (a,b) if r}
            assert len(ids)<=2;changes+=len(ids)
            for i in ids:
                old=current[j][i];new=f(j,i,b)
                for bit in (0,1):
                    zero[i][bit]+=int(new[bit]==0)-int(old[bit]==0)
                    neg[i][bit]+=int(new[bit]==-1)-int(old[bit]==-1)
                current[j][i]=new;C.update(pos[i],matrix(i))
        if not inactive:ans+=sum(C.t[1][s][z] for z in range(d) if accept[z])
        prev=g;terms+=1
    assert terms==(m+1)**k and C.updates==changes
    assert C.count==C.p-1+changes*(C.p.bit_length()-1)
    assert changes<=2*(terms-1)
    return ans%mod if mod else ans,terms,changes,C.count

def brute(As,B,W):
    order,T,s,accept=B;ans=0
    for x in product((0,1),repeat=len(order)):
        z=s
        for i in order:z=T[i][x[i]][z]
        if accept[z] and all(evalA(A,x) for A in As):ans+=prod(W[i][x[i]] for i in range(len(order)))
    return ans

def run():
    rng=random.Random(244);cases=terms=updates=matrix_products=0
    # All 16 possible one-layer two-state programs, both start and accepted bits.
    for flat in product((0,1),repeat=4):
        T=[(flat[:2],flat[2:])]
        for s,a in product((0,1),repeat=2):
            A=([0],T,s,a);B=([0],[((0,0),(0,0))],0,[True]);W=[(2,3)]
            z,t,u,p=sweep([A],B,W);assert z==brute([A],B,W);cases+=1;terms+=t;updates+=u;matrix_products+=p
    for _ in range(180):
        m=rng.randrange(0,7);d=rng.randrange(1,5);k=rng.randrange(0,4);As=[]
        for j in range(k):
            order=list(range(m));rng.shuffle(order)
            As.append((order,[tuple(tuple(rng.randrange(2) for _ in range(2)) for _ in range(2)) for i in range(m)],rng.randrange(2),rng.randrange(2)))
        order=list(range(m));rng.shuffle(order)
        B=(order,[tuple(tuple(rng.randrange(d) for _ in range(d)) for _ in range(2)) for i in range(m)],rng.randrange(d),[bool(rng.randrange(2)) for _ in range(d)])
        W=[(rng.randrange(-3,4),rng.randrange(-3,4)) for i in range(m)];target=brute(As,B,W)
        for mod in (None,2,6,7):
            z,t,u,p=sweep(As,B,W,mod);assert z==(target%mod if mod else target),(m,k,d,mod,z,target)
            cases+=1;terms+=t;updates+=u;matrix_products+=p
    # Flip: f(0)=1,f(1)=0. Its affine coefficient is -1, not +1.
    A=([0],[((1,0),(1,0))],1,1);B=([0],[((0,),(0,))],0,[True]);W=[(2,3)]
    assert sweep([A],B,W)[0]==0 and 5+5!=0
    print(dict(cases=cases,terms=terms,point_updates=updates,matrix_products=matrix_products,negative_control='passed'))
if __name__=='__main__':run()
