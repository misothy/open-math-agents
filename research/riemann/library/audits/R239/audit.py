from itertools import product
from random import Random
import json
from pathlib import Path

def run(A,order,x,s):
    for i in order:s=A[i][x[i]][s]
    return s

def matrix(B,A,w,i,mode,d,mod=None):
    M=[[0]*(2*d) for _ in range(2*d)]
    for s in range(d):
        for p in (0,1):
            for b in (0,1):
                f=A[i][b]; reset=f[0]==f[1]
                if mode=='post' and reset or mode=='reset' and not reset:continue
                flip=0 if mode=='pre' else f[0]
                u=2*s+p;v=2*B[i][b][s]+(p^flip)
                M[u][v]+=w[i][b]
                if mod:M[u][v]%=mod
    return M

def sweep(A,B,oa,ob,w,sa,sb,aa,ab,d,mod=None):
    m=len(oa);N=2*d;z=1;mults=updates=0
    while z<m:z*=2
    identity=[[int(i==j) for j in range(N)] for i in range(N)]
    tree=[identity for _ in range(2*z)]; pos={v:j for j,v in enumerate(ob)}
    def mul(X,Y):
        nonlocal mults
        mults+=1
        Z=[[sum(a*b for a,b in zip(row,col)) for col in zip(*Y)] for row in X]
        return [[v%mod for v in row] for row in Z] if mod else Z
    for i in ob:tree[z+pos[i]]=matrix(B,A,w,i,'post',d,mod)
    for j in range(z-1,0,-1):tree[j]=mul(tree[2*j],tree[2*j+1])
    def upd(i,mode):
        nonlocal updates
        updates+=1;j=z+pos[i];tree[j]=matrix(B,A,w,i,mode,d,mod)
        while j>1:
            j//=2;tree[j]=mul(tree[2*j],tree[2*j+1])
    def extract(p):return sum(tree[1][2*sb+p][2*s+t] for s in ab for t in aa)
    cases=[extract(sa)]
    for i in oa:
        upd(i,'reset');cases.append(extract(0));upd(i,'pre')
    assert mults==(z-1)+2*m*(z.bit_length()-1)
    return ([x%mod for x in cases] if mod else cases),mults,updates

def main():
    rng=Random(239);checks=cases=assignments=products=updates=0
    for _ in range(300):
        m=rng.randrange(0,9);d=rng.randrange(1,5);oa=list(range(m));ob=oa[:];rng.shuffle(oa);rng.shuffle(ob)
        A=[[[rng.randrange(2) for _ in range(2)] for _ in range(2)] for i in oa]
        B=[[[rng.randrange(d) for _ in range(d)] for _ in range(2)] for i in oa]
        w=[[rng.randrange(-3,4) for _ in range(2)] for i in oa];sa=rng.randrange(2);sb=rng.randrange(d);aa=[i for i in range(2) if rng.randrange(2)];ab=[i for i in range(d) if rng.randrange(2)]
        expected=[0]*(m+1)
        for x in product((0,1),repeat=m):
            assignments+=1
            if run(A,oa,x,sa) not in aa or run(B,ob,x,sb) not in ab:continue
            j=max((k+1 for k,i in enumerate(oa) if A[i][x[i]][0]==A[i][x[i]][1]),default=0)
            v=1
            for i in oa:v*=w[i][x[i]]
            expected[j]+=v
        for mod in (None,2,7):
            got,p,u=sweep(A,B,oa,ob,w,sa,sb,aa,ab,d,mod)
            assert got==([x%mod for x in expected] if mod else expected),(m,d,oa,ob,got,expected)
            checks+=1;cases+=len(got);products+=p;updates+=u
    out=dict(random_instances=300,weighted_checks=checks,case_checks=cases,assignments=assignments,matrix_products=products,leaf_updates=updates,status='pass')
    print(json.dumps(out,indent=2));Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
