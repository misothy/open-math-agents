"""Exact adaptive-tree and endpoint stability audit, centered challenge 0."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from functools import lru_cache


def distributions(q, n):
    if q == 1:
        yield (n,)
    else:
        for a in range(n + 1):
            for b in distributions(q - 1, n - a):
                yield (a,) + b


def canonical(q, m, K):
    c = q - 1
    U = 1 - Q(m - 1, c) * K
    return (1 - K/U,) + (K/(c*U),)*c


def evaluate(q, m, table):
    c = q - 1
    @lru_cache(None)
    def bell(h):
        if len(h) == m:
            return Q(1), Q(1)
        mu = table[h]
        ch = [bell(h+(r,)) for r in range(q)]
        w = [mu[r]*ch[r][0] for r in range(q)]
        return sum(w)-max(w[1:]), min([sum(w[1:])]+[ch[r][1] for r in range(q) if mu[r]])
    return bell


def verify(q, m, table, K=None):
    c=q-1; bell=evaluate(q,m,table); B,R=bell(())
    if K is None: K=R
    assert 0<=K<=R and K<=Q(c,c+m-1)
    U=lambda l: 1-Q(l-1,c)*K
    D=lambda h: 1-Q(m-len(h),c)*K-bell(h)[0]
    delta=D(()); assert delta>=0
    coeff=[Q(0)]
    for l in range(1,m+1):
        coeff.append(max(c/U(l),coeff[-1]+1/U(l)))
        assert coeff[-1]==c+sum(1/U(j) for j in range(2,l+1))
    weighted=Q(0); depth_bound=Q(0); tv=Q(0); budget=Q(0); nodes=0
    endpoint=K==Q(c,c+m-1)
    def walk(h,p,z):
        nonlocal weighted,depth_bound,tv,budget,nodes
        l=m-len(h)
        if l==0:
            tv+=max(p-z,0);return
        mu=table[h];star=canonical(q,l,K)
        assert all(v>=0 for v in star) and sum(star)==1
        if p:
            w=[mu[r]*bell(h+(r,))[0] for r in range(q)]
            e=max(w[1:])-K/c
            kids=sum(mu[r]*D(h+(r,)) for r in range(q))
            local=sum(max(a-b,0) for a,b in zip(mu,star))
            assert D(h)==e+kids and e>=0 and kids>=0
            assert U(l)*local<=c*e+kids<=c*D(h)
            assert mu[0]<=star[0]
            nodes+=1;weighted+=p*local;budget+=p*e
            depth_bound+=p*e*(c/U(l)+sum(1/U(j) for j in range(l+1,m+1)))
            if endpoint and h: assert D(h)==0 and mu==star
        for r in range(q):
            if p*mu[r] or z*star[r]:walk(h+(r,),p*mu[r],z*star[r])
    walk((),Q(1),Q(1))
    assert budget==delta and tv<=weighted<=depth_bound<=coeff[m]*delta
    assert coeff[m]<=Q(c+m-1)/U(m)
    if endpoint:
        assert table[()][0]==0 and tv==sum(max(a-b,0) for a,b in zip(table[()],canonical(q,m,K)))
        assert tv<=(c-1)*delta/K
    return nodes,int(endpoint),int(delta>0 and coeff[m]<Q(c+m-1)/U(m)),tv,delta


def main():
    rng=Random(247);trees=nodes=endpoints=improved=sharp=0
    def check(q,m,t,K=None):
        nonlocal trees,nodes,endpoints,improved
        n,e,i,tv,d=verify(q,m,t,K);trees+=1;nodes+=n;endpoints+=e;improved+=i
        return tv,d
    ds=list(distributions(3,2))
    for row in product(ds,repeat=4):
        t={h:tuple(Q(x,2) for x in a) for h,a in zip([(),(0,),(1,),(2,)],row)}
        check(3,2,t)
    for q in (3,5,7):
        for _ in range(70):
            m=rng.randrange(1,4);t={}
            for l in range(m):
                for h in product(range(q),repeat=l):
                    a=[rng.randrange(7) for _ in range(q)]
                    if not any(a): a[0]=1
                    t[h]=tuple(Q(x,sum(a)) for x in a)
            check(q,m,t)
            K=evaluate(q,m,t)(())[1]/2
            check(q,m,t,K)
        c=q-1
        for m in range(1,5):
            K=Q(c,c+m-1)
            t={h:canonical(q,m-l,K) for l in range(m) for h in product(range(q),repeat=l)}
            assert evaluate(q,m,t)(())==(1-Q(m,c)*K,K)
            check(q,m,t,K)
            for frac in (Q(1,4),Q(1,2),Q(1)):
                x=frac/Q(c*(c-1))
                t[()]=(Q(0),)+(Q(1,c)+x,)*(c-1)+(Q(1,c)-(c-1)*x,)
                tv,d=check(q,m,t,K)
                assert d>0 and tv==(c-1)*d/K
                sharp+=1
    print(dict(tree_checks=trees,reached_nodes=nodes,endpoint_checks=endpoints,strict_coefficient_improvements=improved,endpoint_sharp_witnesses=sharp))
if __name__=='__main__':main()
