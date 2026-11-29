"use strict";
function audit(){
  const C={weighted_lifts:0,lifted_solutions:0,spectrum_bins:0,unweighted_size_checks:0,cover_instances:0,cover_yes:0,cover_no:0,optimal_core_counts:0,profile_instances:0,profile_entries:0,profile_witnesses:0,core_optima:0,core_witnesses:0,negative_controls:0};
  let seed=2822026;
  function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;seed>>>=0;return seed%n}
  const ok=(x,m)=>{if(!x)throw Error(m)};
  const bit=i=>1n<<BigInt(i);
  const mask=r=>r.reduce((x,i)=>x^bit(i),0n);
  function pop(x){let z=0;while(x){x&=x-1n;z++}return z}
  const parity=x=>pop(x)%2;
  const set=(x,i)=>Boolean(x&bit(i));
  const cost=(x,w)=>w.reduce((s,v,i)=>s+(set(x,i)?v:0),0);
  function brute(rows,rhs,n){const a=rows.map(mask),out=[];for(let x=0n;x<bit(n);x++)if(a.every((v,i)=>parity(v&x)===rhs[i]))out.push(x);return out}
  function rref(rows,rhs,n){let a=rows.map((r,i)=>mask(r)|(rhs[i]?bit(n):0n)),piv=[],k=0;for(let j=0;j<n;j++){let i=a.findIndex((v,i)=>i>=k&&set(v,j));if(i<0)continue;[a[i],a[k]]=[a[k],a[i]];for(let l=0;l<a.length;l++)if(l!==k&&set(a[l],j))a[l]^=a[k];piv.push(j);k++}if(a.slice(k).some(x=>x===bit(n)))return [];let free=Array.from({length:n},(_,i)=>i).filter(i=>!piv.includes(i));ok(free.length<=18,"audit nullity bound");let out=[];for(let z=0;z<2**free.length;z++){let x=mask(free.filter((_,i)=>z>>i&1));for(let i=0;i<k;i++)if(parity(a[i]&x)!==Number(set(a[i],n)))x|=bit(piv[i]);out.push(x)}return out}
  function lift(rows,rhs,n,w){
    const R=n,lists=rows.map((r,i)=>rhs[i]?[...r,R]:[...r]),use=Array(n+1).fill(0);
    for(const r of lists)for(const i of r)use[i]++;
    const B=lists.reduce((a,r)=>a+Math.max(0,r.length-3),0);
    const p=w.map((v,i)=>Math.max(1,use[i],v)),q=p.map((v,i)=>v-w[i]);
    const L=Math.max(1,use[R]+B+q.filter(v=>v>0).length);
    let next=0;const fresh=()=>next++,alloc=k=>Array.from({length:k},fresh);
    const pos=p.map(alloc),neg=q.map(alloc),root=alloc(L),out=[],negChecks=[];
    const chain=xs=>{for(let j=1;j<xs.length;j++)out.push([xs[j-1],xs[j]])};
    let rootAt=0;const rr=()=>root[rootAt++];
    const at=Array(n).fill(0),copy=i=>i===R?rr():pos[i][at[i]++];
    for(let i=0;i<n;i++){chain(pos[i]);chain(neg[i]);if(q[i]){negChecks.push(out.length);out.push([pos[i].at(-1),neg[i][0],rr()])}}
    chain(root);
    for(const r of lists){const xs=r.map(copy);if(!xs.length)continue;if(xs.length<=3){out.push(xs);continue}let a=fresh(),c=fresh();out.push([xs[0],xs[1],a],[a,c,rr()]);for(let j=2;j<xs.length-2;j++){let b=fresh(),d=fresh();out.push([a,xs[j],b],[b,d,rr()]);a=b}out.push([a,...xs.slice(-2)])}
    const shift=q.reduce((a,b)=>a+b,0)+L+B;
    ok(rootAt===use[R]+B+q.filter(v=>v>0).length,"root accounting");
    ok(next===p.reduce((a,b)=>a+b,0)+q.reduce((a,b)=>a+b,0)+L+2*B,"size accounting");
    return {out,next,shift,L,B,forced:root[0],representatives:pos.map(a=>a[0]),negChecks}
  }
  function verify(rows,rhs,n,w){
    const a=lift(rows,rhs,n,w),deg=Array(a.next).fill(0);
    for(const r of a.out){ok(r.length>=1&&r.length<=3&&new Set(r).size===r.length,"check width");for(const i of r){ok(Number.isInteger(i)&&i>=0&&i<a.next,"invalid selector");deg[i]++}}
    ok(Math.max(...deg)<=3,"primal width");
    const direct=brute(rows,rhs,n),actual=rref([...a.out,[a.forced]],[...a.out.map(()=>0),1],a.next),seen=new Set(),h1=new Map(),h2=new Map(),inc=(h,k)=>h.set(k,(h.get(k)||0)+1);
    const project=y=>mask(a.representatives.flatMap((v,i)=>set(y,v)?[i]:[]));
    for(const x of direct)inc(h1,a.shift+cost(x,w));
    for(const y of actual){const x=project(y);ok(direct.includes(x),"inverse validity");ok(!seen.has(x),"inverse uniqueness");seen.add(x);ok(pop(y)===a.shift+cost(x,w),"additive weight");inc(h2,pop(y));C.lifted_solutions++}
    ok(seen.size===direct.length,"surjectivity");ok(h1.size===h2.size&&[...h1].every(([k,v])=>h2.get(k)===v),"full spectrum");
    C.spectrum_bins+=h1.size;C.weighted_lifts++;
    if(w.every(x=>x===1)){const M=rows.reduce((s,r)=>s+r.length,0)+rhs.reduce((a,b)=>a+b,0);ok(a.next<=n+6*M+1,"linear selector bound");C.unweighted_size_checks++}
    return {a,actual,project}
  }
  for(let t=0;t<620;t++){const n=rnd(10),r=rnd(11),rows=Array.from({length:r},()=>Array.from({length:n},(_,i)=>i).filter(()=>rnd(5)<2)),rhs=rows.map(()=>rnd(2)),w=Array.from({length:n},()=>t%2?1:rnd(6));verify(rows,rhs,n,w)}
  let dense=[];
  for(const n of [4,16,64,256]){let rows=Array.from({length:n},()=>[0]),rhs=rows.map(()=>1),a=lift(rows,rhs,n,Array(n).fill(1));let old=(n+1)*(2*n)+2*n;ok(a.next<old,"linear improvement");dense.push({n,old_selectors:old,new_selectors:a.next});C.unweighted_size_checks++}
  for(let t=0;t<250;t++){
    const q=1+rnd(3),v=3*q,all=[];for(let i=0;i<v;i++)for(let j=i+1;j<v;j++)for(let k=j+1;k<v;k++)all.push([i,j,k]);
    const m=Math.min(all.length,rnd(10)),triples=[];for(let i=0;i<m;i++)triples.push(all.splice(rnd(all.length),1)[0]);
    if(t%3===0){triples.length=0;for(let i=0;i<q;i++)triples.push([3*i,3*i+1,3*i+2]);if(q>1)triples.push([0,1,3])}
    const N=triples.length,rows=Array.from({length:v},(_,i)=>triples.flatMap((s,j)=>s.includes(i)?[j]:[])),rhs=rows.map(()=>1);
    let exact=0;for(let z=0n;z<bit(N);z++){let covered=Array(v).fill(0);for(let i=0;i<N;i++)if(set(z,i))for(const j of triples[i])covered[j]++;if(covered.every(x=>x===1))exact++}
    const augmented=rows.map(r=>[...r,N]);for(let i=1;i<q;i++)augmented.push([N+i-1,N+i]);
    const s=[...rhs,...Array(q-1).fill(0)],{a,actual,project}=verify(augmented,s,N+q,Array(N+q).fill(1));
    const k=a.shift+q,minimum=Math.min(...actual.map(pop)),opts=actual.filter(x=>pop(x)===k);
    ok(minimum===k&&opts.length===exact+1,"known optimum count");
    const fallback=mask(Array.from({length:q},(_,i)=>N+i));ok(opts.filter(y=>project(y)===fallback).length===1,"explicit optimum");
    for(const y of opts){const z=project(y);if(z!==fallback){ok((z>>BigInt(N))===0n&&pop(z)===q,"non-fallback exact cover");let cov=Array(v).fill(0);triples.forEach((s,i)=>{if(set(z,i))s.forEach(j=>cov[j]++)});ok(cov.every(x=>x===1),"cover inverse")}}
    C.cover_instances++;if(exact)C.cover_yes++;else C.cover_no++;C.optimal_core_counts+=opts.length;
  }
  const INF=Infinity;
  function graphProfile(rows,b,w,n,U){
    const N=2*(n+1),d=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i===j?0:INF)),z=Array.from({length:N},()=>Array(N).fill(0n));
    for(let i=0;i<rows.length;i++){const r=rows[i];if(r.length>2)continue;let u=r[0]??n,v=r[1]??n;for(let p=0;p<2;p++){let a=2*u+p,c=2*v+(p^b[i]);if(w[i]<d[a][c]){d[a][c]=d[c][a]=w[i];z[a][c]=z[c][a]=bit(i)}}}
    for(let k=0;k<N;k++)for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(d[i][k]+d[k][j]<d[i][j]){d[i][j]=d[i][k]+d[k][j];z[i][j]=z[i][k]^z[k][j]}
    let odd=INF,oz=0n;for(let i=0;i<=n;i++)if(d[2*i][2*i+1]<odd){odd=d[2*i][2*i+1];oz=z[2*i][2*i+1]}
    const size=2**U.length,P=Array.from({length:size},()=>[INF,INF]),Z=Array.from({length:size},()=>[0n,0n]);P[0][0]=0;
    for(let S=1;S<size;S++){if(pop(BigInt(S))%2)continue;let i=0;while(!(S>>i&1))i++;for(let j=i+1;j<U.length;j++)if(S>>j&1){const T=S^(1<<i)^(1<<j);for(let p=0;p<2;p++)for(let a=0;a<2;a++){const v=P[T][p^a]+d[2*U[i]][2*U[j]+a];if(v<P[S][p]){P[S][p]=v;Z[S][p]=Z[T][p^a]^z[2*U[i]][2*U[j]+a]}}}}
    const F=P.map((r,S)=>r.map((v,p)=>Math.min(v,r[p^1]+odd))),W=Z.map((r,S)=>r.map((v,p)=>P[S][p]<=P[S][p^1]+odd?v:Z[S][p^1]^oz));
    return {F,W,P,odd}
  }
  function subsetData(rows,b,w,n,x){let s=0n,p=0,c=0;for(let i=0;i<rows.length;i++)if(set(x,i)){s^=mask(rows[i]);p^=b[i];c+=w[i]}return {s,p,c}}
  function testGraph(rows,b,w,n){
    const highs=rows.flatMap((r,i)=>r.length>2?[i]:[]),lows=rows.flatMap((r,i)=>r.length<=2?[i]:[]),U0=[...new Set(highs.flatMap(i=>rows[i]))].sort((a,b)=>a-b),U=[...U0,n],uMask=mask(U0);
    const local=s=>U0.reduce((v,i,j)=>v|(set(s,i)?1<<j:0),0),withDummy=s=>s|(pop(BigInt(s))%2?1<<U0.length:0);
    const {F,W}=graphProfile(rows,b,w,n,U);
    const ref=Array.from({length:2**U.length},()=>[INF,INF]);
    for(let t=0;t<2**lows.length;t++){const x=mask(lows.filter((_,j)=>t>>j&1)),r=subsetData(rows,b,w,n,x);if(r.s&~uMask)continue;const S=withDummy(local(r.s));ref[S][r.p]=Math.min(ref[S][r.p],r.c)}
    for(let S=0;S<F.length;S++)for(let p=0;p<2;p++){ok(F[S][p]===ref[S][p],"low boundary parity optimum");C.profile_entries++;if(F[S][p]<INF){const r=subsetData(rows,b,w,n,W[S][p]);ok(!(W[S][p]&mask(highs))&&!(r.s&~uMask)&&withDummy(local(r.s))===S&&r.p===p&&r.c===F[S][p],"low witness");C.profile_witnesses++}}
    const B=2**U0.length,H=Array(2*B).fill(INF),J=Array(2*B).fill(0n);H[0]=0;
    let h=H,jj=J;for(const i of highs){const v=local(mask(rows[i]))|(b[i]?B:0),hh=h.slice(),kk=jj.slice();for(let x=0;x<2*B;x++)if(h[x]+w[i]<hh[x^v]){hh[x^v]=h[x]+w[i];kk[x^v]=jj[x]^bit(i)}h=hh;jj=kk}
    let best=INF,chosen=0n;for(let S=0;S<B;S++)for(let p=0;p<2;p++){const x=S+p*B,low=withDummy(S),c=h[x]+F[low][1^p];if(c<best){best=c;chosen=jj[x]^W[low][1^p]}}
    let truth=INF;for(let x=0n;x<bit(rows.length);x++){let r=subsetData(rows,b,w,n,x);if(!r.s&&r.p)truth=Math.min(truth,r.c)}
    ok(best===truth,"full near-width-two optimum");C.core_optima++;if(best<INF){const r=subsetData(rows,b,w,n,chosen);ok(!r.s&&r.p===1&&r.c===best,"reconstructed optimum");C.core_witnesses++}C.profile_instances++;
  }
  for(let t=0;t<550;t++){const n=rnd(8),m=rnd(13),rows=Array.from({length:m},()=>{let r=Array.from({length:n},(_,i)=>i).filter(()=>rnd(5)<2);return rnd(4)?r.slice(0,rnd(3)):r}),b=rows.map(()=>rnd(2)),w=rows.map(()=>rnd(9));testGraph(rows,b,w,n)}
  // Negative control 1: omit sign-changing check for a repeated selector.
  const a=lift([[0],[0]],[1,1],1,[1]),bad=a.out.filter((_,i)=>i!==a.negChecks[0]);ok(rref([...bad,[a.forced]],[...bad.map(()=>0),1],a.next).some(y=>pop(y)!==a.shift+1),"missing sign check");C.negative_controls++;
  // Negative control 2: no odd path between terminals, but a disjoint odd loop supplies parity.
  const g=graphProfile([[0,1],[]],[0,1],[2,3],2,[0,1,2]);ok(g.P[3][1]===INF&&g.F[3][1]===5,"odd cycle correction indispensable");C.negative_controls++;
  return {...C,size_examples:dense}
}
console.log(JSON.stringify({seed:2822026,verdict:"PASS",...audit()},null,2));
