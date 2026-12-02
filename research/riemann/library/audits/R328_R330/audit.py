#!/usr/bin/env python3
"""Independent root classification, exact grid optimization and actual quadratic sum-check games."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter, defaultdict
from math import lcm
import random, json

class Field:
 def __init__(self,q):self.q=q;self.p=3 if q==9 else q
 def add(self,a,b):
  if self.q!=9:return (a+b)%self.q
  return (a%3+b%3)%3+3*((a//3+b//3)%3)
 def neg(self,a):return self.mul(a,self.p-1)
 def sub(self,a,b):return self.add(a,self.neg(b))
 def mul(self,a,b):
  if self.q!=9:return a*b%self.q
  u,v=a%3,a//3;x,y=b%3,b//3
  return (u*x-v*y)%3+3*((u*y+v*x)%3)
 def sum(self,xs):
  a=0
  for x in xs:a=self.add(a,x)
  return a
 def inv(self,x):return next(y for y in range(self.q) if self.mul(x,y)==1)
 def eval(self,c,x):return self.add(c[0],self.mul(x,self.add(c[1],self.mul(c[2],x))))

def groups(f):
 u=f.inv(2);seen={u};out=[(u,)]
 for x in range(f.q):
  if x in seen:continue
  y=f.sub(f.mul(2,x),1)
  z=f.mul(u,f.add(1,f.neg(f.inv(y))))
  g=tuple(sorted({x,z}));assert not seen.intersection(g);seen.update(g);out.append(g)
 return out

def params(q):
 a=3 if q%4==1 else 1;b=(q-a)//2
 return a,b,a+b

def local(q,k):
 a,b,g=params(q);assert 0<=k<=F(g-1,g)
 if q==3:return (1+k)/2,(1-k)/2,k
 if k<=F(q-2,q):return F(2,q),F(1,q),F(1,q)
 x=(1-k)/2;y=(1-2*b*x)/a
 return (x+y if a==1 else 2*y),x,y

def frontier(q,m,K):
 a,b,g=params(q);s=F(q-2,q)
 cap=F(1,3*2**(m-1)-1) if q==3 else F(g-1,g)*s**(m-1)
 if K>cap:return None
 B=F(1);schedule=[]
 for ell in range(1,m+1):
  loss,x,y=local(q,K/B);schedule.append((x,y));B*=1-loss
 return B,schedule

def weights(f,xy):
 x,y=xy;w=[None]*f.q
 for g in groups(f):
  for r in g:w[r]=x if len(g)==2 else y
 assert sum(w)==1
 return w

def comps(n,k):
 if k==1:yield (n,);return
 for i in range(n+1):
  for z in comps(n-i,k-1):yield (i,)+z

def run():
 rng=random.Random(328330);stats=Counter();catalog={}
 for q in (3,5,7,9,11,13,17,19,23,29,31):
  f=Field(q);gs=groups(f);a,b,g=params(q);assert Counter(map(len,gs))=={1:a,2:b}
  owner={x:i for i,G in enumerate(gs) for x in G};sets=defaultdict(set);polys=defaultdict(list)
  for c in product(range(q),repeat=3):
   vs=tuple(f.eval(c,x) for x in range(q));delta=f.add(vs[0],vs[1]);polys[delta].append((c,vs))
   if c!=(0,0,0):sets[delta].add(frozenset(i for i,v in enumerate(vs) if v==0))
   stats['polynomials_classified']+=1
  true_max={frozenset(G) for G in gs};false_max={frozenset((i,j)) for i,j in combinations(range(q),2) if owner[i]!=owner[j]}
  maximal=lambda s:{S for S in s if not any(S<T for T in s)}
  assert maximal(sets[0])==true_max
  for delta in range(1,q):assert maximal(sets[delta])==false_max;stats['nonzero_claim_root_catalogues']+=1
  catalog[q]=(f,gs,polys);stats['fields']+=1
  for t in range(101):
   k=F(g-1,g)*F(t,100);L,x,y=local(q,k);w=weights(f,(x,y));C=1-max(sum(w[i] for i in G) for G in gs)
   assert C>=k and max(sum(w[i] for i in S) for S in false_max)==L
   stats['exact_local_witnesses']+=1
  if q<=9:
   for w in comps(8,q):
    C=1-F(max(sum(w[i] for i in G) for G in gs),8);L=F(max(sum(w[i] for i in S) for S in false_max),8)
    assert L>=local(q,C)[0];stats['integer_grid_distributions']+=1
  for m in range(1,7):
   cap=F(1,3*2**(m-1)-1) if q==3 else F(g-1,g)*F(q-2,q)**(m-1)
   for t in range(41):
    K=cap*F(t,40);B,sc=frontier(q,m,K);B0=F(1)
    for xy in sc:
     w=weights(f,xy);C=B0*(1-max(sum(w[i] for i in G) for G in gs));assert C>=K
     B0*=1-max(sum(w[i] for i in S) for S in false_max)
    assert B0==B
    if q==3:assert B==F(1,2**m)-(1-F(1,2**m))*K
    else:
     s=F(q-2,q);assert B==s**(m-1)*(1-local(q,K/s**(m-1))[0])
    stats['exact_frontier_witnesses']+=1
   assert frontier(q,m,cap+F(1,10**6)) is None;stats['infeasible_boundary_controls']+=1
 # Independent continuous LP using the unsymmetrized root-mask inequalities.
 import numpy as np
 from scipy.optimize import linprog
 for q,(f,gs,polys) in catalog.items():
  a,b,g=params(q);owner={x:i for i,G in enumerate(gs) for x in G};pairs=[(i,j) for i,j in combinations(range(q),2) if owner[i]!=owner[j]]
  for t in range(21):
   K=F(g-1,g)*F(t,20);A=[];rhs=[]
   for G in gs:
    row=[0]*(q+1)
    for x in G:row[x]=1
    A.append(row);rhs.append(float(1-K))
   for i,j in pairs:
    row=[0]*(q+1);row[i]=row[j]=1;row[-1]=-1;A.append(row);rhs.append(0)
   sol=linprog([0]*q+[1],A_ub=A,b_ub=rhs,A_eq=[[1]*q+[0]],b_eq=[1],bounds=[(0,None)]*(q+1),method='highs')
   assert sol.success and abs(sol.fun-float(local(q,K)[0]))<1e-8;stats['unsymmetrized_lp_checks']+=1
 # Actual polynomial messages, actual claims and exact integer-probability game.
 def actual_game(q,m,schedule,seed):
  f,gs,polys=catalog[q];rr=random.Random(seed)
  # dense random degree<=2 polynomial in every coordinate
  terms=[(ex,rr.randrange(q)) for ex in product(range(3),repeat=m)]
  def evalF(xs):
   vals=[]
   for ex,c in terms:
    for x,e in zip(xs,ex):
     for _ in range(e):c=f.mul(c,x)
    vals.append(c)
   return f.sum(vals)
  def honest_claim(h):return f.sum(evalF(h+z) for z in product(range(2),repeat=m-len(h)))
  den=[lcm(*(v.denominator for h,w in schedule.items() if len(h)==i for v in w)) for i in range(m)]
  suffix=[1]*(m+1)
  for i in range(m-1,-1,-1):suffix[i]=suffix[i+1]*den[i]
  def recurse(h):
   i=len(h);hc=honest_claim(h)
   if i==m:return [0 if c==hc else 1 for c in range(q)],1,None
   children=[recurse(h+(x,)) for x in range(q)];childclaims=[honest_claim(h+(x,)) for x in range(q)];mu=schedule[h];ww=[int(v*den[i]) for v in mu];W=[ww[x]*children[x][0][f.add(childclaims[x],1)] for x in range(q)]
   # actual honest quadratic, interpolate from full enumeration of degree<=2
   B=[];C=None
   for c in range(q):
    best=None
    for co,vs in polys[c]:
     val=sum(ww[x]*children[x][0][vs[x]] for x in range(q));stats['actual_message_candidates']+=1
     if best is None or val<best:best=val
     if c==hc and vs!=tuple(childclaims) and (C is None or val<C):C=val
    B.append(best)
   assert B[hc]==0 and C is not None
   assert len({B[c] for c in range(q) if c!=hc})==1
   groupmax=max(sum(W[x] for x in G) for G in gs);owner={x:i for i,G in enumerate(gs) for x in G};pairmax=max(W[x]+W[y] for x,y in combinations(range(q),2) if owner[x]!=owner[y])
   assert C==sum(W)-groupmax and B[f.add(hc,1)]==sum(W)-pairmax
   reachable=[F(C,suffix[i])]+[children[x][2] for x in range(q) if ww[x] and children[x][2] is not None]
   stats['actual_history_checks']+=1
   return B,suffix[i],min(reachable)
  B,D,C=recurse(());return F(B[f.add(honest_claim(()),1)],D),C
 for q in (3,5,7,9):
  f,gs,_=catalog[q];a,b,g=params(q)
  for m in (1,2,3) if q<=7 else (1,2):
   cap=F(1,3*2**(m-1)-1) if q==3 else F(g-1,g)*F(q-2,q)**(m-1)
   for K in (F(0),cap/2,cap):
    B,sc=frontier(q,m,K);sch={h:weights(f,sc[m-len(h)-1]) for i in range(m) for h in product(range(q),repeat=i)}
    got,C=actual_game(q,m,sch,rng.randrange(10**9));assert got==B and C>=K;stats['actual_attainment_games']+=1
   for _ in range(5):
    sch={}
    for i in range(m):
     for h in product(range(q),repeat=i):
      w=[rng.randrange(6) for x in range(q)];w[0]+=1;sch[h]=[F(v,sum(w)) for v in w]
    got,C=actual_game(q,m,sch,rng.randrange(10**9));opt=frontier(q,m,C);assert opt is not None and got<=opt[0];stats['actual_adaptive_games']+=1
 print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':run()
