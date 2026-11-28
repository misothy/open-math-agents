"""Exact bounded-degree Boolean-ring PC closure, GF(2), independent of Lean.
Multiplication uses the entire allowed linear subspace, not merely basis rows:
compute the kernel of the forbidden-high-degree projection of each image.
"""
from audit import compact

def insert(B,p):
    while p:
        k=p.bit_length()-1
        if k not in B:B[k]=p;return True
        p^=B[k]
    return False

def mul(p,j):
    out=0
    while p:
        lo=p&-p; m=lo.bit_length()-1;p^=lo
        out^=1<<(m|(1<<j))
    return out

def clause(c):
    p=1
    for l in c:
        q=mul(p,abs(l)-1)
        p=q if l<0 else p^q
    return p

def pc(F,n,d):
    high=sum(1<<m for m in range(1<<n) if m.bit_count()>d)
    B={}
    for c in F:
        p=clause(c)
        if not p&high:insert(B,p)
    while True:
        if 0 in B:return True
        old=len(B);rows=list(B.values())
        for j in range(n):
            forbidden={}
            for row in rows:
                p=mul(row,j)
                while p&high:
                    k=(p&high).bit_length()-1
                    if k not in forbidden:forbidden[k]=p;break
                    p^=forbidden[k]
                else:insert(B,p)
        if old==len(B):return False

def main():
    n=2;H=compact(n,[(0,1)]);pool=[(1,),(-1,),(2,),(-2,),(1,2),(1,-2),(-1,2),(-1,-2)]
    count=0;by_degree=[0]*3
    for s in range(1<<len(pool)):
        G=[c for i,c in enumerate(pool) if s>>i&1]
        for d in range(3):
            a=pc(G,2,d);b=pc(G+H,5,d);assert a==b,(G,d,a,b)
            count+=1;by_degree[d]+=a
    assert by_degree[0]==0
    assert not pc([(1,2),(1,-2),(-1,2),(-1,-2)],2,1)
    assert pc([(1,2),(1,-2),(-1,2),(-1,-2)],2,2)
    assert pc([()],2,0)
    print(dict(pc_budget_comparisons=count,refutable_by_degree=by_degree,negative_and_positive_controls='passed'))
if __name__=='__main__':main()
