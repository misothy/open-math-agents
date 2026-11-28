"""Exact rational stability checks for the R243 quantitative theorem."""
from audit import distributions,bellman
from fractions import Fraction as Q
from itertools import product
import random

def verify(q,m,mu):
    c=q-1;u=pow(2,-1,q);calc=bellman(q,m,mu);B,K=calc(());D=1-Q(m,c)*K-B
    def U(l):return 1-Q(l-1,c)*K
    def slack(h):return 1-Q(m-len(h),c)*K-calc(h)[0]
    def star(l):return tuple(1-K/U(l) if r==u else K/(c*U(l)) for r in range(q))
    local=0;budget=Q(0);path_tv=Q(0);weighted_tv=Q(0);sharp=0
    def walk(h,p,z):
        nonlocal local,budget,path_tv,weighted_tv,sharp
        l=m-len(h)
        if not l:
            path_tv+=abs(p-z)/2;return
        w=mu(h);s=star(l)
        if p:
            costs=[w[r]*calc(h+(r,))[0] for r in range(q)]
            e=max(costs[r] for r in range(q) if r!=u)-K/c
            kids=sum(w[r]*slack(h+(r,)) for r in range(q))
            d=slack(h);tv=sum(abs(a-b) for a,b in zip(w,s))/2
            assert e>=0 and kids>=0 and d==e+kids and p*d<=D
            assert tv<= (c*e+kids)/U(l)<=c*d/U(l)
            assert all(abs(w[r]-s[r])<=((c-1)*e+w[r]*slack(h+(r,)))/U(l) for r in range(q) if r!=u and w[r])
            assert w[u]<=s[u]
            local+=1;budget+=p*e;weighted_tv+=p*tv;sharp+=int(d>0 and tv==c*d/U(l))
        for r in range(q):
            if p*w[r] or z*s[r]:walk(h+(r,),p*w[r],z*s[r])
    walk((),Q(1),Q(1))
    assert budget==D
    assert path_tv<=weighted_tv<=Q(c+m-1)*D/U(m)
    return local,sharp

def main():
    rng=random.Random(2431);trees=nodes=sharp=0;q=3;m=2;ds=tuple(distributions(q,2))
    for row in product(ds,repeat=4):
        table={():tuple(Q(x,2) for x in row[0])};table.update({(i,):tuple(Q(x,2) for x in row[i+1]) for i in range(q)})
        a,b=verify(q,m,table.__getitem__);trees+=1;nodes+=a;sharp+=b
    for q in (3,5,7):
        for _ in range(50):
            m=rng.randrange(1,4);table={}
            for l in range(m):
                for h in product(range(q),repeat=l):
                    raw=[rng.randrange(6) for _ in range(q)]
                    if not any(raw):raw[0]=1
                    table[h]=tuple(Q(x,sum(raw)) for x in raw)
            a,b=verify(q,m,table.__getitem__);trees+=1;nodes+=a;sharp+=b
    witnesses=0
    for q in (3,5,7):
        c=q-1;u=pow(2,-1,q)
        for m in (2,3,4):
            K=Q(c,2*(c+m-1));U=1-Q(m-1,c)*K
            for j in (1,2,3):
                d=Q(j,4)*(U-K)/c
                def mu(h):
                    l=m-len(h);V=1-Q(l-1,c)*K
                    C=K+c*d if not h else K
                    return tuple(1-C/V if r==u else C/(c*V) for r in range(q))
                B,R=bellman(q,m,mu)(());assert R==K and 1-Q(m,c)*K-B==d
                a,b=verify(q,m,mu);assert b>=1
                trees+=1;nodes+=a;sharp+=b;witnesses+=1
    print('stability trees, reached local nodes, sharp local equalities, explicit sharpness witnesses:',trees,nodes,sharp,witnesses)

if __name__=='__main__':main()
