#!/usr/bin/env python3
import random,itertools as I,json,collections
# Arithmetic in Z/qZ[z], or Z[z] for q=0. Tuples, trimmed.
class Ring:
 def __init__(self,q):self.q=q
 def norm(self,v):
  a=[x%self.q if self.q else x for x in v]
  while len(a)>1 and a[-1]==0:a.pop()
  return tuple(a)
 def c(self,x):return self.norm([x])
 def add(self,a,b):return self.norm([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
 def neg(self,a):return self.norm([-x for x in a])
 def sub(self,a,b):return self.add(a,self.neg(b))
 def mul(self,a,b):
  v=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):v[i+j]+=x*y
  return self.norm(v)
 def prod(self,seq):
  v=self.c(1)
  for a in seq:v=self.mul(v,a)
  return v
 def sum(self,seq):
  v=self.c(0)
  for a in seq:v=self.add(v,a)
  return v
 def ev(self,a,z):return self.c(sum(x*z**i for i,x in enumerate(a)))[0]

def rectangular(R,rows,n,stats):
 # rows: maps col -> formal weight, preserve structural support.
 if any(not row for row in rows):return R.c(0)
 ex=[row for row in rows if len(row)>2]; ordinary=[row for row in rows if len(row)<=2]; k=len(ex)
 adj=[[] for _ in range(n)]; ends=[]
 for row in ordinary:
  e=len(ends); v=tuple(row); ends.append(row)
  for x in v:adj[x].append(e)
 seen=set(); factors=[]; trees=[]
 for root in range(n):
  if root in seen:continue
  vs=[root];seen.add(root);es=set()
  for v in vs:
   for e in adj[v]:
    es.add(e)
    for u in ends[e]:
     if u not in seen:seen.add(u);vs.append(u)
  if len(es)>len(vs):return R.c(0)
  # peel leaves in unicyclic components, otherwise reroot tree.
  if len(es)==len(vs):
   active=set(es); inc={v:set(adj[v])&es for v in vs}; stack=[v for v in vs if len(inc[v])==1 and len(ends[next(iter(inc[v]))])==2]; factor=R.c(1)
   while stack:
    v=stack.pop()
    if len(inc[v])!=1:continue
    e=next(iter(inc[v])); row=ends[e]
    if len(row)!=2:continue
    factor=R.mul(factor,row[v]);active.remove(e);inc[v].remove(e)
    u=next(x for x in row if x!=v);inc[u].remove(e)
    if len(inc[u])==1:stack.append(u)
   if len(active)==1:
    e=next(iter(active)); assert len(ends[e])==1; cyc=next(iter(ends[e].values()))
   else:
    e0=next(iter(active)); v0=next(iter(ends[e0])); e=e0; v=v0; a=b=R.c(1); count=0
    while True:
     u=next(x for x in ends[e] if x!=v); a=R.mul(a,ends[e][v]); b=R.mul(b,ends[e][u]); count+=1
     e=next(x for x in inc[u] if x!=e);v=u
     if e==e0:break
    assert count==len(active);cyc=R.add(a,b)
   factors.append(R.mul(factor,cyc));stats['cycles']+=1
  else:
   assert len(es)==len(vs)-1
   # tree messages along edge: product of all edges oriented away from root.
   par={root:None}; order=[root]; child={v:[] for v in vs}
   for v in order:
    for e in adj[v]:
     u=next(x for x in ends[e] if x!=v)
     if u not in par:par[u]=(v,e);child[v].append((u,e));order.append(u)
   down={}; up={root:R.c(1)}
   for v in reversed(order):down[v]=R.prod(R.mul(ends[e][u],down[u]) for u,e in child[v])
   for v in order:
    vals=[R.mul(ends[e][u],down[u]) for u,e in child[v]]; pre=[R.c(1)];suf=[R.c(1)]*(len(vals)+1)
    for val in vals:pre.append(R.mul(pre[-1],val))
    for i in reversed(range(len(vals))):suf[i]=R.mul(vals[i],suf[i+1])
    for i,(u,e) in enumerate(child[v]):up[u]=R.prod([up[v],pre[i],suf[i+1],ends[e][v]])
   trees.append({v:R.mul(up[v],down[v]) for v in vs});stats['trees']+=1
 # Each tree can be left unused by exceptional rows, or assigned one exceptional row.
 if len(trees)<k:return R.c(0)
 dp=[R.c(0)]*(1<<k);dp[0]=R.c(1)
 for T in trees:
  free=R.sum(T.values()); weights=[R.sum(R.mul(row[v],w) for v,w in T.items() if v in row) for row in ex]
  nxt=[R.mul(d,free) for d in dp]
  for s,d in enumerate(dp):
   for i,w in enumerate(weights):
    if not s>>i&1:nxt[s|1<<i]=R.add(nxt[s|1<<i],R.mul(d,w));stats['dp']+=1
  dp=nxt
 return R.mul(R.prod(factors),dp[-1])

def injection(R,rows,n):
 return R.sum(R.prod(row[j] for row,j in zip(rows,p)) for p in I.permutations(range(n),len(rows)) if all(j in row for row,j in zip(rows,p)))

def bits(j,l):return tuple(j>>i&1 for i in reversed(range(l)))
def L(R,y,j):return R.prod(v if b else R.sub(R.c(1),v) for v,b in zip(y,bits(j,len(y))))
def Dpair(R,x,y):return R.sub(R.c(1),R.prod(R.add(R.mul(a,b),R.mul(R.sub(R.c(1),a),R.sub(R.c(1),b))) for a,b in zip(x,y)))
def direct(R,A,Y):
 n=len(A);return R.prod([*(Dpair(R,Y[i],Y[j]) for i in range(n) for j in range(i)),*(R.sum(R.mul(R.c(w),L(R,y,j)) for j,w in row.items()) for row,y in zip(A,Y))])
def message(R,A,prefix,i,t,stats):
 n=len(A);l=(n-1).bit_length(); past=[prefix[j*l:(j+1)*l] for j in range(i)];pr=prefix[i*l:]; z=(0,1)
 pref=R.prod([*(Dpair(R,x,y) for a,x in enumerate(past) for y in past[:a]),*(R.sum(R.mul(R.c(w),L(R,x,j)) for j,w in row.items()) for x,row in zip(past,A))]); W=[R.prod(R.sub(R.c(1),L(R,x,j)) for x in past) for j in range(n)]
 vals=[]
 for suffix in I.product((0,1),repeat=l-t-1):
  y=pr+[z]+[R.c(x) for x in suffix]; w=[R.mul(W[j],R.sub(R.c(1),L(R,y,j))) for j in range(n)]; rows=[{j:R.mul(R.c(a),w[j]) for j,a in row.items()} for row in A[i+1:]]
  v=rectangular(R,rows,n,stats);stats['rect_calls']+=1
  vals.append(R.prod([v,*(Dpair(R,x,y) for x in past),R.sum(R.mul(R.c(a),L(R,y,j)) for j,a in A[i].items())]))
 return R.mul(pref,R.sum(vals))
def brute_message(R,A,prefix):
 n=len(A);l=(n-1).bit_length();pos=len(prefix)
 def term(s):
  v=prefix+[(0,1)]+[R.c(x) for x in s];return direct(R,A,[v[i*l:(i+1)*l] for i in range(n)])
 return R.sum(term(s) for s in I.product((0,1),repeat=n*l-pos-1))
def run():
 rng=random.Random(316318);stats=collections.Counter(); mods=[0,2,3,4,6,8,17,101]
 # Exhaustive supports for rectangular 0-3 rows and <=3 cols, plus larger random polynomial weights.
 for n in range(1,4):
  for r in range(n+1):
   for mask in range(1<<(n*r)):
    R=Ring(mods[(mask+r+n)%len(mods)]);rows=[{j:R.norm([rng.randint(-2,3),rng.randint(-1,2)]) for j in range(n) if mask>>(i*n+j)&1} for i in range(r)]
    assert rectangular(R,rows,n,stats)==injection(R,rows,n);stats['rect_tests']+=1
 for _ in range(300):
  n=rng.randrange(2,8);r=rng.randrange(n+1);R=Ring(rng.choice(mods));rows=[{j:R.norm([rng.randint(-3,4),rng.randint(-2,3)]) for j in rng.sample(range(n),rng.randrange(n+1))} for i in range(r)]
  assert rectangular(R,rows,n,stats)==injection(R,rows,n);stats['rect_tests']+=1
 # Full symbolic message vs exhaustive Boolean suffix summation of the actual factored polynomial.
 for case in range(100):
  n=2 if case<25 else 3 if case<85 else 4;l=(n-1).bit_length();R=Ring(mods[case%len(mods)]);A=[{j:rng.randint(-3,4) for j in rng.sample(range(n),rng.randrange(n+1))} for i in range(n)];prefix=[];claim=rectangular(R,[{j:R.c(w) for j,w in row.items()} for row in A],n,stats)
  for pos in range(n*l):
   i,t=divmod(pos,l);p=message(R,A,prefix,i,t,stats);oracle=brute_message(R,A,prefix);assert p==oracle,(A,prefix,p,oracle);assert len(p)<=n+1;assert R.c(R.ev(p,0)+R.ev(p,1))==claim
   if len(p)>2:stats['nonlinear_messages']+=1
   if R.ev(p,0) and R.ev(p,1):stats['both_nonzero']+=1
   z=rng.randint(-3,5);prefix.append(R.c(z));claim=R.c(R.ev(p,z));stats['messages']+=1;stats['brute_terms']+=1<<(n*l-pos-1)
  assert claim==direct(R,A,[prefix[i*l:(i+1)*l] for i in range(n)]);stats['transcripts']+=1
 # Slack-tree factors: one edge, two free orientations, no exceptional rows.
 R=Ring(0);assert rectangular(R,[{0:R.c(2),1:R.c(3)}],3,stats)==R.c(5)
 # Two identity rows: first message is quadratic, not multilinear.
 assert message(R,[{0:R.c(1)[0]},{1:1}],[],0,0,stats)==(1,-2,1);stats['controls']=2
 print(json.dumps(dict(sorted(stats.items())),sort_keys=True))
if __name__=='__main__':run()
