#!/usr/bin/env python3
"""Direct polynomial enumeration, LP and exact global-frontier checks."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
from functools import lru_cache
import random,json
import numpy as np
from scipy.optimize import linprog

class Field:
 def __init__(self,q):self.q=q; self.binary=q in (2,4,8);self.mod={2:3,4:7,8:11}.get(q)
 def add(self,x,y):return x^y if self.binary else (x+y)%self.q
 def mul(self,x,y):
  if not self.binary:return x*y%self.q
  v=0
  while y:
   if y&1:v^=x
   y>>=1;x<<=1
   if x&self.q:x^=self.mod
  return v
 def ev(self,c,x):
  y=0
  for a in reversed(c):y=self.add(self.mul(y,x),a)
  return y

def minimal(s):return {a for a in s if not any(b<a for b in s)}
def catalogs(q,d):
 f=Field(q);sets=[set() for _ in range(q)];count=0
 for c in product(range(q),repeat=d+1):
  if not any(c):continue
  v=[f.ev(c,x) for x in range(q)];delta=f.add(v[0],v[1]);sets[delta].add(frozenset(i for i,a in enumerate(v) if a));count+=1
 out=[minimal(s) for s in sets];assert all(s==out[1] for s in out[1:]);return out[0],out[1],count

def BC(w,T,H):return min(sum(w[i] for i in a) for a in H),min(sum(w[i] for i in a) for a in T)

def closed(q,d,U,K):
 if d>=q:
  if K:return None
  w=[U/2,U/2]+[F(0)]*(q-2);return U/2,w
 if d==q-1:
  if K>U/F(q-1):return None
  x=(U-(q-2)*K)/2;return x,[x,x]+[K]*(q-2)
 if d==q-2 and q>=4:
  if K>2*U/q:return None
  y=K/2;x=(U-(q-2)*y)/2;return x+y,[x,x]+[y]*(q-2)
 if d==q-2 and q==3:
  if K>U:return None
  x=K/2;y=U-K;return x+y,[x,x,y]
 if d==2 and q in (4,8,16,32):
  s=F(q-2,q)
  if K>s*U:return None
  return s*U,[U/q]*q
 raise ValueError((q,d))

def lp(q,T,H,U,K):
 # maximize z with z<=w(S) for each false support, w(S)>=K for true supports
 rows=[];rhs=[]
 for S in T:rows.append([-int(i in S) for i in range(q)]+[0]);rhs.append(-float(K))
 for S in H:rows.append([-int(i in S) for i in range(q)]+[1]);rhs.append(0)
 r=linprog([0]*q+[-1],A_ub=rows,b_ub=rhs,A_eq=[[1]*q+[0]],b_eq=[float(U)],bounds=(0,None),method='highs')
 if r.status==2:return None
 assert r.success,r.message
 return r.x[-1]

def comps(n,k):
 if k==1:yield (n,);return
 for i in range(n+1):
  for v in comps(n-i,k-1):yield (i,)+v

def global_cap(q,d,m):
 if d>=q:return F(0)
 if d==q-1:return F(1,(2*q-3)*2**(m-1)-(q-2))
 if d==q-2 and q>=4:return F(2,2*(q-2)*2**(m-1)-(q-4))
 if d==q-2 and q==3:return F(2,m+1)
 return F(q-2,q)**m

def global_B(q,d,m,K):
 if d>=q:return F(1,2**m)
 if d==q-1:return F(1,2**m)-(q-2)*(1-F(1,2**m))*K
 if d==q-2 and q>=4:return F(1,2**m)-F(q-4,2)*(1-F(1,2**m))*K
 if d==q-2 and q==3:return 1-m*K/2
 return F(q-2,q)**m

def run():
 rng=random.Random(331333);stats=Counter();catalog={}
 for q,d in [(2,1),(2,2),(3,1),(3,2),(3,3),(4,2),(4,3),(4,4),(5,3),(5,4),(5,5),(7,5),(8,2)]:
  # q=7,d=5: 117648 polynomials, feasible exact enumeration.
  T,H,n=catalogs(q,d);stats['polynomials']+=n;stats['catalogs']+=1;catalog[q,d]=(T,H)
  # check exact minimal support sets where a direct combinatorial characterization applies
  E={0,1};O=set(range(2,q))
  if d>=q or d==q-1:
   assert H=={frozenset([0]),frozenset([1])}
   assert T==({frozenset()} if d>=q else {frozenset(E)}|{frozenset([i]) for i in O})
  elif d==q-2:
   assert H=={frozenset([i,j]) for i in E for j in O}
   assert T=={frozenset(E)}|{frozenset(s) for s in combinations(O,2)}
  elif d==2:
   assert T=={frozenset(set(range(q))-{i,i^1}) for i in range(q)}
   assert H=={frozenset(set(range(q))-{i,j}) for i,j in combinations(range(q),2) if i^j!=1}
  for U in (F(1),F(2,7)):
   for k in range(13):
    K=U*F(k,12);v=closed(q,d,U,K);ref=lp(q,T,H,U,K);stats['linear_programs']+=1
    assert (ref is None)==(v is None),(q,d,U,K,v,ref)
    if v:
     B,w=v;assert sum(w)==U and min(w)>=0 and BC(w,T,H)[0]==B and BC(w,T,H)[1]>=K
     assert abs(float(B)-ref)<1e-8;stats['exact_local_witnesses']+=1
  if q<=5:
   for raw in comps(7,q):
    w=[F(x,7) for x in raw];B,C=BC(w,T,H);assert B<=closed(q,d,F(1),C)[0];stats['grid_distributions']+=1
  for m in range(1,8):
   cap=global_cap(q,d,m)
   for j in range(21):
    K=cap*F(j,20);U=F(1);sc=[]
    for _ in range(m):
     B,w=closed(q,d,U,K);assert BC(w,T,H)[0]==B and BC(w,T,H)[1]>=K;sc.append(w);U=B
    assert U==global_B(q,d,m,K);stats['global_witnesses']+=1
   K=cap+F(1,10000);U=F(1)
   for _ in range(m):
    v=closed(q,d,U,K)
    if v is None:break
    U=v[0]
   else:raise AssertionError('cap exceeded')
   stats['infeasible_controls']+=1
  # Independently generate full actual adaptive challenge trees; compute the error-state game
  # by enumerating every coefficient tuple for every nonzero error, not using catalog formulas.
  if q<=5 and d<=4:
   f=Field(q);polys=[[] for _ in range(q)]
   for c in product(range(q),repeat=d+1):
    if not any(c):continue
    v=tuple(f.ev(c,x) for x in range(q));polys[f.add(v[0],v[1])].append(v)
   for trial in range(8):
    m=2 if trial<6 else 3
    @lru_cache(None)
    def go(h):
     if len(h)==m:return (F(0),)+(F(1),)*(q-1),None
     raw=[rng.randrange(5) for _ in range(q)];raw[0]+=1;mu=[F(v,sum(raw)) for v in raw];kids=[go(h+(i,)) for i in range(q)]
     vals=[]
     for delta in range(q):
      vals.append(min(sum(mu[i]*kids[i][0][v[i]] for i in range(q)) for v in polys[delta]));stats['actual_message_candidates']+=len(polys[delta])
     B=vals[1];assert all(x==B for x in vals[1:]);w=[mu[i]*kids[i][0][1] for i in range(q)];assert (B,vals[0])==BC(w,T,H)
     K=min([vals[0]]+[kids[i][1] for i in range(q) if mu[i] and kids[i][1] is not None]);stats['actual_histories']+=1
     return (F(0),)+tuple(vals[1:]),K
    v,K=go(());assert K<=global_cap(q,d,m) and v[1]<=global_B(q,d,m,K);stats['adaptive_games']+=1
 print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':run()
