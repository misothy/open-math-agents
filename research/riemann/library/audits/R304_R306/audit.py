import itertools as I, random, json
from collections import Counter, defaultdict
R=random.Random(304306); stats=Counter()
def keys(*dims): return I.product(*(range(1<<d) for d in dims))
def sub(s):
    a=s
    while True:
        yield a
        if a==0: break
        a=(a-1)&s

def transform(d,pos,bits,upper,inv,mod):
    for i in range(bits):
        bit=1<<i
        for key in list(d):
            if bool(key[pos]&bit)==upper: continue
            other=key[:pos]+(key[pos]^bit,)+key[pos+1:]
            d[key]=mod(d[key]+(-1 if inv else 1)*d[other])
    return d

def mm(A,B,mod):
    m,n,p=len(A),len(B),len(B[0]);
    if min(m,n,p)==1:
        stats['ring_scalar_mults']+=m*n*p
        return [[mod(sum(A[i][k]*B[k][j] for k in range(n))) for j in range(p)] for i in range(m)]
    def quad(A):
        m,n=len(A)//2,len(A[0])//2
        return [ [row[c*n:(c+1)*n] for row in A[r*m:(r+1)*m]] for r,c in I.product(range(2),repeat=2)]
    def add(A,B,s=1):return [[mod(a+s*b) for a,b in zip(u,v)] for u,v in zip(A,B)]
    a,b,c,d=quad(A);e,f,g,h=quad(B)
    p1=mm(add(a,d),add(e,h),mod);p2=mm(add(c,d),e,mod);p3=mm(a,add(f,h,-1),mod);p4=mm(d,add(g,e,-1),mod);p5=mm(add(a,b),h,mod);p6=mm(add(c,a,-1),add(e,f),mod);p7=mm(add(b,d,-1),add(g,h),mod)
    q1=add(add(add(p1,p4),p5,-1),p7);q2=add(p3,p5);q3=add(p2,p4);q4=add(add(add(p1,p2,-1),p3),p6)
    return [u+v for u,v in zip(q1,q2)]+[u+v for u,v in zip(q3,q4)]

def fast(F,G,j,x,y,z,a,b,c,h,mod):
    F=transform(F.copy(),0,j,True,False,mod);G=transform(G.copy(),0,j,True,False,mod)
    F={( *key,r):v if key[0].bit_count()==r else 0 for key,v in F.items() for r in range(j+1)}
    G={( *key,r):v if key[0].bit_count()==r else 0 for key,v in G.items() for r in range(j+1)}
    for Q in (F,G):transform(Q,0,j,False,False,mod);transform(Q,5,h,False,False,mod)
    transform(G,3,a,True,False,mod)
    out={(*key,r):0 for key in keys(j,y,b,z,c,h) for r in range(2*j+1)}
    Y=list(keys(y,b));X=list(keys(x,a));Z=list(keys(z,c));before=stats['ring_scalar_mults']
    for S,D in keys(j,h):
        for r,t in I.product(range(j+1),repeat=2):
            A=[[F[S,X0,Y0,A0,B0,D,r] for X0,A0 in X] for Y0,B0 in Y]
            B=[[G[S,X0,Z0,((1<<a)-1)^A0,C0,D,t] for Z0,C0 in Z] for X0,A0 in X]
            P=mm(A,B,mod)
            for i,(Y0,B0) in enumerate(Y):
                for l,(Z0,C0) in enumerate(Z):
                    q=(S,Y0,B0,Z0,C0,D,r+t);out[q]=mod(out[q]+P[i][l])
    d=min(x+a,y+b,z+c);expected=(1<<(j+h+x+a+y+b+z+c-3*d))*7**d*(j+1)**2
    assert stats['ring_scalar_mults']-before==expected
    stats['expected_ring_scalar_mults']+=expected
    transform(out,0,j,False,True,mod);transform(out,5,h,False,True,mod)
    ans={key:mod(sum((-2)**(r-key[0].bit_count())*out[(*key,r)] for r in range(key[0].bit_count(),2*j+1))) for key in keys(j,y,b,z,c,h)}
    assert all(v==0 for key,v in out.items() if key[-1]<key[0].bit_count())
    return transform(ans,0,j,True,True,mod)

def monotone(F,G,j,x,y,z,a,b,c,h):
    full=(1<<a)-1
    # Precompute exact right interval sums using only additions. The interval
    # [lo,hi] splits on a free bit, each interval depends on two shorter ones.
    A=G.copy();transform(A,3,a,True,False,lambda x:x)
    from functools import lru_cache
    @lru_cache(None)
    def interval(g,X,Z,req,C,lo,hi):
        if lo==hi:return A[g,X,Z,req,C,lo]
        bit=(hi^lo)&-(hi^lo)
        return interval(g,X,Z,req,C,lo|bit,hi)+interval(g,X,Z,req,C,lo,hi^bit)
    out={};count=0
    for s,Y,B,Z,C,L in keys(j,y,b,z,c,h):
        total=0
        for f,X,A0 in keys(j,x,a):
            for M in sub(L):
                total+=F[f,X,Y,A0,B,M]*interval(s^f,X,Z,full^A0,C,L^M,L);count+=1
        out[s,Y,B,Z,C,L]=total
    expected=(1<<(2*j+x+y+z+a+b+c))*3**h
    assert count==expected;stats['monotone_mults']+=count;stats['expected_monotone_mults']+=expected
    stats['interval_cache_entries']+=interval.cache_info().currsize
    return out

def oracle(F,G,j,x,y,z,a,b,c,h,kblock,emb,mod):
    # Actual syndrome keys after a random injective linear embedding; the K
    # block is (p,q,p+q). Independent child coordinate reconstruction.
    J,X,Y,Z,P,Q=emb
    def v(m,basis):
        out=0
        for i,b in enumerate(basis):
            if m>>i&1:out^=b
        return out
    p=v(kblock,P);q=v(kblock,Q);full=(1<<a)-1
    left=[(p^v(f,J)^v(X0,X)^v(Y0,Y),A,B,M,val) for (f,X0,Y0,A,B,M),val in F.items()]
    right=[(q^v(g,J)^v(X0,X)^v(Z0,Z),A,C,N,val) for (g,X0,Z0,A,C,N),val in G.items()]
    outputs={(p^q^v(s,J)^v(Y0,Y)^v(Z0,Z),B,ZC,L):(s,Y0,B,Z0,ZC,L) for s,Y0,B,Z0,ZC,L in keys(j,y,b,z,c,h)}
    assert len(outputs)==1<<(j+y+b+z+c+h)
    out={t:0 for t in outputs.values()}
    for u,A,B,M,f in left:
        for w,A1,C,N,g in right:
            if A|A1!=full:continue
            t=outputs.get((u^w,B,C,M|N))
            if t is not None:out[t]=mod(out[t]+f*g);stats['compatible_pairs']+=1
    return out

def basis(n):
    # start standard independent basis then random invertible elementary row operations
    bs=[1<<i for i in range(n)]
    if n>1:
        for _ in range(5*n):
            i,k=R.sample(range(n),2);bs[i]^=bs[k]
    return bs

def test(dims,modulus,k):
    j,x,y,z,a,b,c,h=dims;mod=(lambda t:t%modulus) if modulus else (lambda t:t)
    raw=basis(j+x+y+z+2*k);emb=[];off=0
    for d in (j,x,y,z,k,k):emb.append(raw[off:off+d]);off+=d
    for K in range(1<<k):
        F={key:R.randrange(7) for key in keys(j,x,y,a,b,h)};G={key:R.randrange(7) for key in keys(j,x,z,a,c,h)}
        signedF={key:v-3 for key,v in F.items()};signedG={key:v-3 for key,v in G.items()}
        want=oracle(signedF,signedG,*dims,K,emb,mod);got=fast(signedF,signedG,*dims,mod);assert want==got,(dims,modulus,want,got)
        want2=oracle(F,G,*dims,K,emb,lambda x:x);got2=monotone(F,G,*dims);assert want2==got2
        stats['blocks']+=1;stats['outputs']+=len(got);stats['ring_'+str(modulus)]+=1
    stats['instances']+=1

# all 0/1 dimensions for complete category boundary coverage, plus larger cases.
for d in I.product(range(2),repeat=8):test(d,R.choice([0,2,3,4,6,8,9,16,17]),R.randrange(2))
for m in [0,2,3,4,6,8,9,16,17]:
    for _ in range(8):
        d=tuple(R.randrange(3) if i in (0,1,2,3,7) else R.randrange(2) for i in range(8))
        if sum(d)>10:continue
        test(d,m,R.randrange(2))
# Fooling-set check: actual two cross products for every pair of selected
# complementary partitions, including affine compatibility.
for j,x,a,h in I.product(range(3),repeat=4):
    if j+x+a+h>7:continue
    for L in range(1<<h):
        pairs=[(f,X,A,M) for f,X,A in keys(j,x,a) for M in sub(L)]
        full=(1<<a)-1
        def cross(u,v):return u[0]==v[0] and u[1]==v[1] and u[2]|(full^v[2])==full and u[3]|(L^v[3])==L
        for u in pairs:assert cross(u,u)
        for u,v in I.combinations(pairs,2):assert not(cross(u,v) and cross(v,u));stats['fooling_pair_checks']+=1
        stats['fooling_sets']+=1
# Walsh inverse fails in characteristic 2: all-one and all-zero 2-vectors
# have identical forward transform, but distinct XOR convolutions with delta.
assert [(1+1)%2,(1-1)%2]==[0,0];stats['negative_controls']+=1
print(json.dumps(dict(stats),sort_keys=True))
