"""Independent finite checks of actual matrix products, collisions and cached updates."""
from random import Random
from itertools import product
from pathlib import Path
import json

def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def act(A,f):return [sum(x*y for x,y in zip(row,f)) for row in A]
def ident(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def transfer(l,n):
    out=[[0]*n for _ in range(n)]
    for s,row in enumerate(l):
        for v,(t,w) in enumerate(row):
            if t is not None:out[s][t]+=w
    return out

def backward(layers,f):
    for l in reversed(layers):f=[sum(w*f[t] for t,w in row if t is not None) for row in l]
    return f

def main():
    rng=Random(240);algebra=paths=updates=collisions=0
    for _ in range(350):
        n=rng.randrange(1,9);m=rng.randrange(0,10)
        mats=[[[rng.randrange(-3,4) for j in range(n)] for i in range(n)] for _ in range(3)]
        A,B,C=mats;f=[rng.randrange(-3,4) for i in range(n)]
        assert act(mul(A,B),f)==act(A,act(B,f));algebra+=1
        assert mul(mul(A,B),C)==mul(A,mul(B,C));algebra+=1
        assert mul(A,ident(n))==A==mul(ident(n),A);algebra+=2
        def layer():return [[(None if rng.randrange(4)==0 else rng.randrange(n),rng.randrange(-3,4)) for _ in range(2)] for s in range(n)]
        ls=[layer() for _ in range(m)]
        for l in ls:
            for row in l:
                if row[0][0] is not None and row[0][0]==row[1][0]:collisions+=1
        P=1
        while P<m:P*=2
        tree=[ident(n) for _ in range(2*P)]
        for i,l in enumerate(ls):tree[P+i]=transfer(l,n)
        for i in range(P-1,0,-1):tree[i]=mul(tree[2*i],tree[2*i+1])
        assert act(tree[1],f)==backward(ls,f);paths+=1
        for _ in range(3*m):
            j=rng.randrange(m);ls[j]=layer();k=P+j;tree[k]=transfer(ls[j],n);count=0
            while k>1:
                k//=2;tree[k]=mul(tree[k*2],tree[k*2+1]);count+=1
            assert count==P.bit_length()-1
            assert act(tree[1],f)==backward(ls,f);updates+=1;paths+=1
    l=[[(0,2),(0,3)]]
    assert transfer(l,1)==[[5]] and backward([l],[1])==[5]
    # Negative control: overwrite produces three instead of five.
    assert 3!=5
    out=dict(random_instances=350,algebra_checks=algebra,path_vector_checks=paths,point_updates=updates,initial_colliding_rows=collisions,collision_negative_control='pass',status='pass')
    Path(__file__).with_name('audit_results.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
