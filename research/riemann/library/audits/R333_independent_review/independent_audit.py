#!/usr/bin/env python3
"""Root-set classification and exact LP certificates, independently of R333."""
from itertools import combinations,product
from fractions import Fraction as F
from collections import Counter
import json
import numpy as np
from scipy.optimize import linprog

def catalog(q,d):
 mask=(1<<q)-1
 if d>=q:return {0},{1,2}
 T=set();H=set()
 for k in (d,d-1):
  for z in combinations(range(q),k):
   a=b=1
   for u in z:a=a*(-u)%q;b=b*(1-u)%q
   s=mask^sum(1<<x for x in z)
   if (k<d or (a+b)%q==0) and not any(t&s==t for t in T):T.add(s)
   if ((a+b)%q!=0 if k==d else a!=0 or b!=0) and not any(t&s==t for t in H):H.add(s)
 return T,H

def brute(q,d):
 T=set();H=set()
 for c in product(range(q),repeat=d+1):
  if not any(c):continue
  vs=[sum(a*pow(x,i,q) for i,a in enumerate(c))%q for x in range(q)]
  (T if (vs[0]+vs[1])%q==0 else H).add(sum(1<<i for i,v in enumerate(vs) if v))
 def mins(ss):
  out=set()
  for s in sorted(ss,key=int.bit_count):
   if not any(t&s==t for t in out):out.add(s)
  return out
 return mins(T),mins(H)

def rat(v):return F(float(v)).limit_denominator(10**7)
def certificate(q,T,H,K=None):
 sets=sorted(T) if K is None else sorted(T)+sorted(H)
 A=np.array([[-((s>>i)&1) for i in range(q)]+[int(K is None or j>=len(T))] for j,s in enumerate(sets)],dtype=np.int64)
 b=[F(0) if K is None or j>=len(T) else -K for j in range(len(sets))]
 c=[0]*q+[-1]
 r=linprog(c,A_ub=A,b_ub=list(map(float,b)),A_eq=[[1]*q+[0]],b_eq=[1],bounds=(0,None),method='highs')
 assert r.success,r.message
 x=list(map(rat,r.x));y=list(map(rat,r.ineqlin.marginals));u=rat(r.eqlin.marginals[0])
 # Exact primal and dual feasibility and equal objective. Solver only proposes certificates.
 assert all(v>=0 for v in x) and sum(x[:q])==1
 assert all(sum(int(a)*v for a,v in zip(row,x))<=rhs for row,rhs in zip(A,b))
 assert all(v<=0 for v in y)
 for i in range(q+1):assert sum(int(A[j,i])*y[j] for j in range(len(y)))+(u if i<q else 0)<=c[i]
 assert -x[-1]==sum(v*w for v,w in zip(b,y))+u
 return x[-1],len(sets)

def run():
 stats=Counter();examples=[]
 for q in (2,3,5,7,11,13):
  for d in range(1,q+1):
   T,H=catalog(q,d);stats['catalogs']+=1;stats['minimal_true_supports']+=len(T);stats['minimal_false_supports']+=len(H)
   if q**(d+1)<=125000:
    assert (T,H)==brute(q,d),(q,d);stats['exhaustive_catalog_comparisons']+=1;stats['coefficient_tuples']+=q**(d+1)-1
   cap,n=certificate(q,T,H);stats['exact_rigidity_duals']+=1;stats['constraints_checked']+=n
   for ratio in (F(0),F(1,4),F(1,2),F(3,4),F(1)):
    K=cap*ratio;B,n=certificate(q,T,H,K);stats['exact_frontier_duals']+=1;stats['constraints_checked']+=n
    expected=None
    if d>=q:expected=F(1,2);assert cap==0
    elif d==q-1:expected=(1-(q-2)*K)/2;assert cap==F(1,q-1)
    elif d==q-2 and q>=4:expected=F(1,2)-F(q-4,4)*K;assert cap==F(2,q)
    elif d==q-2 and q==3:expected=1-K/2;assert cap==1
    elif d==2 and q>=5:
     a=3 if q%4==1 else 1;b=(q-a)//2;g=a+b;s=F(q-2,q);assert cap==1-F(1,g)
     x=(1-K)/2;y=(1-b*(1-K))/a
     expected=s if K<=s else 1-(x+y if a==1 else 2*y)
    if expected is not None:assert B==expected,(q,d,K,B,expected);stats['closed_formula_checks']+=1
    if q==11 and d==5:examples.append([str(K),str(B)])
 print(json.dumps({'counts':dict(sorted(stats.items())),'q11_d5_K_B':examples},sort_keys=True))
if __name__=='__main__':run()
