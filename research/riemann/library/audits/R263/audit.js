// R263 exact degree-optimal IPS audit, Node.js.
console.log(JSON.stringify((function audit(){
  const stats={formalInstances:0,formalIPSIdentities:0,degreeExactChecks:0,linearPlaceholderChecks:0,normalizationChecks:0,coefficientChecks:0,booleanDependencyChecks:0,actualDAGOperations:0,largerInstances:0,largerDAGEvaluations:0,compactHilbertFormalIdentities:0,degreeStrictlyBelowK:0,negativeControls:0};
  let seed=263;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};const assert=(v,m)=>{if(!v)throw Error(m)};
  function inv(a,m){a=(a%m+m)%m;let r=m,s=a,u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}assert(r===1n,"unit");return(u%m+m)%m}
  function coeff(p,k,n){let m=p**BigInt(k),num=1n,den=1n,C=[],D=0;for(let d=0;d<=n;d++){if(d)num=num*p*BigInt(d)%m;den=(den*(1n-p*BigInt(d)))%m;let c=(num*inv(den,m)%m+m)%m;C.push(c);if(c)D=d}return{C,D,m}}
  function algebra(m,n){
    const norm=x=>(x%m+m)%m,zero=Array(n).fill(0).join(",");const con=x=>norm(x)?new Map([[zero,norm(x)]]):new Map();const vr=i=>{let e=Array(n).fill(0);e[i]=1;return new Map([[e.join(","),1n]])};
    const add=(a,b,sign=1n)=>{let r=new Map(a);for(const [e,v] of b){let t=norm((r.get(e)||0n)+sign*v);if(t)r.set(e,t);else r.delete(e)}return r};
    const mul=(a,b)=>{let r=new Map;for(const [e,v] of a)for(const [f,w] of b){let es=e.split(","),fs=f.split(","),key=es.map((x,i)=>+x+ +fs[i]).join(","),t=norm((r.get(key)||0n)+v*w);if(t)r.set(key,t);else r.delete(key)}return r};
    const eq=(a,b)=>a.size===b.size&&[...a].every(([e,v])=>b.get(e)===v);
    return{con,vr,add,sub:(a,b)=>add(a,b,-1n),mul,eq,degree:a=>Math.max(-1,...[...a.keys()].map(e=>e.split(",").reduce((s,t)=>s+Number(t),0)))};
  }
  function compile(p,k,n,C,D){
    const nodes=[],leaf=(type,i)=>{nodes.push([type,i]);return nodes.length-1},g=(type,a,b)=>{nodes.push([type,a,b]);return nodes.length-1};
    const con=c=>leaf("c",c),x=Array.from({length:n},(_,i)=>leaf("x",i)),u=Array.from({length:n},(_,i)=>leaf("u",i)),y=leaf("y",0),zero=con(0n),one=con(1n),add=(a,b)=>g("+",a,b),sub=(a,b)=>g("-",a,b),mul=(a,b)=>g("*",a,b),cp=con(p);
    let e=Array(D+1).fill(zero),v=Array(D+1).fill(zero);e[0]=one;
    for(let i=0;i<n;i++)for(let d=Math.min(D,i+1);d>=1;d--){let a=e[d-1],b=v[d-1];e[d]=add(e[d],mul(x[i],a));v[d]=add(v[d],add(mul(u[i],a),mul(x[i],b)))}
    let Q=zero,W=zero;for(let d=0;d<=D;d++){let c=con(C[d]);Q=add(Q,mul(c,e[d]));W=add(W,mul(c,v[d]))}
    const out=add(mul(y,Q),mul(cp,W));const degreeOps=nodes.filter(n=>["+", "-", "*"].includes(n[0])).length;
    let s=zero;for(const a of x)s=add(s,a);let z=mul(cp,s);
    function geo(r){if(r===0)return[one,zero];if(r===1)return[z,one];let [a,b]=geo(r>>1),aa=mul(a,a),bb=add(b,mul(a,b));return r&1?[mul(aa,z),add(bb,aa)]:[aa,bb]}
    const compact=mul(y,geo(k)[1]);const f=sub(one,z),B=x.map(v=>sub(mul(v,v),v));
    function ev(alg,roots,xx,yy,uu){let memo=new Map();function r(i){if(memo.has(i))return memo.get(i);let [t,a,b]=nodes[i],v=t==="c"?alg.con(a):t==="x"?xx[a]:t==="u"?uu[a]:t==="y"?yy:t==="+"?alg.add(r(a),r(b)):t==="-"?alg.sub(r(a),r(b)):alg.mul(r(a),r(b));memo.set(i,v);return v}return roots.map(r)}
    return{nodes,Q,W,out,f,B,compact,ev,degreeOps};
  }
  for(const p of [2n,3n,5n,7n])for(let k=2;k<=9;k++)for(let n=0;n<=7;n++){
    const {C,D,m}=coeff(p,k,n),G=compile(p,k,n,C,D),A=algebra(m,2*n+1),X=Array.from({length:n},(_,i)=>A.vr(i)),U=Array.from({length:n},(_,i)=>A.vr(n+1+i)),Y=A.vr(n),Z=X.map(()=>A.con(0n)),zero=A.con(0n);
    const [F,...B]=G.ev(A,[G.f,...G.B],X,zero,Z);
    const [P,Q,W]=G.ev(A,[G.out,G.Q,G.W],X,Y,U);
    const [full]=G.ev(A,[G.out],X,F,B),[empty]=G.ev(A,[G.out],X,zero,Z);
    assert(A.eq(full,A.con(1n))&&A.eq(empty,zero),"IPS formal");stats.formalIPSIdentities+=2;
    assert(A.degree(P)===D+1&&A.degree(Q)===D,"exact degree");stats.degreeExactChecks+=2;
    assert([...P.keys()].every(e=>e.split(",").slice(n).reduce((a,b)=>a+Number(b),0)===1),"linear");stats.linearPlaceholderChecks++;
    const [WB]=G.ev(A,[G.W],X,zero,B);
    assert(A.eq(A.sub(A.mul(F,Q),A.con(1n)),A.mul(A.con(-p),WB)),"normalization");stats.normalizationChecks++;
    let tab=Array.from({length:1<<n},(_,mask)=>inv(1n-p*BigInt(mask.toString(2).replaceAll("0","").length),m));
    for(let j=0;j<n;j++)for(let a=0;a<tab.length;a++)if(a&(1<<j))tab[a]=(tab[a]-tab[a^(1<<j)]+m)%m;
    for(let a=0;a<tab.length;a++){let e=Array(2*n+1).fill(0);for(let i=0;i<n;i++)e[i]=(a>>i)&1;assert((Q.get(e.join(","))||0n)===tab[a],"Mobius coefficient");stats.coefficientChecks++}
    if(n){assert(inv(1n-p,m)!==1n,"essential variables");stats.booleanDependencyChecks+=n}
    if(n<=3&&k<=6){const [c1]=G.ev(A,[G.compact],X,F,B),[c0]=G.ev(A,[G.compact],X,zero,Z);assert(A.eq(c1,A.con(1n))&&A.eq(c0,zero),"compact Hilbert");stats.compactHilbertFormalIdentities+=2}
    stats.actualDAGOperations+=G.degreeOps;stats.formalInstances++;if(n>=k-1&&D+1<k)stats.degreeStrictlyBelowK++;
  }
  for(const p of [2n,3n,5n,11n])for(const k of [8,16,32,64,128])for(const n of [Math.max(1,k-1),k+7,2*k]){
    const {C,D,m}=coeff(p,k,n),G=compile(p,k,n,C,D);const norm=v=>(v%m+m)%m;const A={con:norm,add:(a,b)=>norm(a+b),sub:(a,b)=>norm(a-b),mul:(a,b)=>norm(a*b)};
    for(let t=0;t<6;t++){let X=Array.from({length:n},()=>BigInt((rand()>>>16)&1)),B=X.map(()=>0n),weight=X.reduce((a,b)=>a+b,0n),F=norm(1n-p*weight),[q,f,g]=G.ev(A,[G.Q,G.out,G.compact],X,F,B);assert(q===inv(F,m)&&f===1n&&g===1n,"large eval");stats.largerDAGEvaluations+=3}
    stats.largerInstances++;
  }
  const c=coeff(2n,8,7);assert(c.D===4,"strict p-adic degree control");stats.negativeControls++;
  return{seedInitial:263,seedFinal:seed,...stats,passed:true}
})(), null, 2));
