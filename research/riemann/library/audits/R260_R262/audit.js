// R260-R262 exact formal-polynomial and integer regression. Node.js, no dependencies.
console.log(JSON.stringify((function audit(){
  let seed=260262;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};const pick=n=>(rng()>>>8)%n;const assert=(v,m)=>{if(!v)throw Error(m)};
  const stats={finiteFieldCases:0,formalOriginalProofs:0,formalForwardIdentities:0,formalReverseIdentities:0,formalFrobeniusGateChecks:0,placeholderLinearityChecks:0,emittedOps:0,maxForwardRatio:0,primePowerCases:0,primePowerFormalProofs:0,hilbertLiftFormalProofs:0,crtCases:0,crtFormalProofs:0,inverseCoefficientChecks:0,degreeFamilyChecks:0,booleanMobiusChecks:0,negativeControls:0};
  function ring(q,extension=false){
    if(extension){assert(q===4,"extension");const mul=(a,b)=>{let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7}return r};return{q,add:(a,b)=>a^b,sub:(a,b)=>a^b,mul}}
    return{q,add:(a,b)=>(a+b)%q,sub:(a,b)=>(a-b+q)%q,mul:(a,b)=>a*b%q};
  }
  function poly(K,n){
    const z=Array(n).fill(0).join(","), C=a=>a?new Map([[z,a]]):new Map(), V=i=>{let e=Array(n).fill(0);e[i]=1;return new Map([[e.join(","),1]])};
    const add=(a,b,minus=false)=>{let c=new Map(a);for(const [e,v] of b){let w=minus?K.sub(c.get(e)||0,v):K.add(c.get(e)||0,v);if(w)c.set(e,w);else c.delete(e)}return c};
    const mul=(a,b)=>{let c=new Map();for(const [e,v] of a)for(const [f,w] of b){let u=e.split(",").map((x,i)=>+x+ +f.split(",")[i]).join(","),t=K.add(c.get(u)||0,K.mul(v,w));if(t)c.set(u,t);else c.delete(u)}return c};
    function pow(a,k){let r=C(1);while(k){if(k&1)r=mul(r,a);k>>=1;if(k)a=mul(a,a)}return r}
    const eq=(a,b)=>a.size===b.size&&[...a].every(([e,v])=>b.get(e)===v);
    return{C,V,add,sub:(a,b)=>add(a,b,true),mul,pow,eq};
  }
  function dag(K){
    let a=[],intern=new Map();function leaf(op,v){const k=op+":"+v;if(intern.has(k))return intern.get(k);const i=a.length;a.push({op,v});intern.set(k,i);return i}
    let ops=0;const g=(op,l,r)=>{ops++;a.push({op,l,r});return a.length-1};const c=v=>leaf("c",v),x=i=>leaf("x",i),y=i=>leaf("y",i),u=i=>leaf("u",i),add=(l,r)=>g("+",l,r),sub=(l,r)=>g("-",l,r),mul=(l,r)=>g("*",l,r);
    function pow(v,k){if(k===0)return c(1);if(k===1)return v;let h=pow(v,k>>1);let b=mul(h,h);return k&1?mul(b,v):b}
    function geom(v,k){if(k===0)return[c(1),c(0)];if(k===1)return[v,c(1)];let [p,s]=geom(v,k>>1);let p2=mul(p,p),s2=add(s,mul(p,s));return k&1?[mul(p2,v),add(s2,p2)]:[p2,s2]}
    function ev(P,out,xx,yy,uu){let memo=new Map();function e(i){if(memo.has(i))return memo.get(i);let v=a[i],r=v.op==="c"?P.C(v.v):v.op==="x"?xx[v.v]:v.op==="y"?yy[v.v]:v.op==="u"?uu[v.v]:v.op==="+"?P.add(e(v.l),e(v.r)):v.op==="-"?P.sub(e(v.l),e(v.r)):P.mul(e(v.l),e(v.r));memo.set(i,r);return r}return e(out)}
    return{a,c,x,y,u,add,sub,mul,pow,geom,ev,ops:()=>ops};
  }
  for(const q of [2,3,4,5,7])for(let t=0;t<45;t++){
    const K=ring(q,q===4),G=dag(K),P=poly(K,5),zero=G.c(0),one=G.c(1),x=[G.x(0),G.x(1)],B=x.map(v=>G.sub(G.mul(v,v),v));
    let f=[x[0],x[1],G.c(pick(q))];for(let z=0;z<3;z++){let l=f[pick(f.length)],r=f[pick(f.length)];f.push([G.add,G.sub,G.mul][pick(3)](l,r))}
    const F=[f.at(-1),G.sub(one,f.at(-1)),f[pick(f.length)]],fEnd=G.a.length;
    const Y=F.map((_,i)=>G.y(i)),U=x.map((_,i)=>G.u(i));let sum=G.add(Y[0],Y[1]);let cancel=G.sub(G.mul(Y[0],B[0]),G.mul(U[0],F[0]));let noise=G.mul(G.sub(sum,one),G.mul(Y[1],G.add(Y[2],U[1])));let C=G.add(sum,G.add(cancel,noise)),pEnd=G.a.length;
    const XX=[P.V(0),P.V(1)], BB=XX.map(v=>P.sub(P.mul(v,v),v)), UU=[P.V(2),P.V(3)], ZZ=[P.C(0),P.C(0),P.C(0)],ZB=[P.C(0),P.C(0)],FF=F.map(v=>G.ev(P,v,XX,ZZ,ZB));
    assert(P.eq(G.ev(P,C,XX,FF,BB),P.C(1))&&P.eq(G.ev(P,C,XX,ZZ,ZB),P.C(0)),"source IPS");stats.formalOriginalProofs+=2;
    const start=G.ops(), E=new Map(),powers=new Map();const qpow=i=>{if(!powers.has(i))powers.set(i,G.pow(i,q));return powers.get(i)};
    function frob(i){if(E.has(i))return E.get(i);const v=G.a[i];let e;
      if(v.op==="x")e=G.mul(U[v.v],G.geom(i,q-1)[1]);else if(v.op==="c")e=zero;else if(v.op==="+")e=G.add(frob(v.l),frob(v.r));else if(v.op==="-")e=G.sub(frob(v.l),frob(v.r));else if(v.op==="*")e=G.add(G.mul(qpow(v.r),frob(v.l)),G.mul(v.l,frob(v.r)));else throw Error("non-input");
      E.set(i,e);return e}
    F.forEach(frob);for(const [i,e] of E){let a=G.ev(P,i,XX,ZZ,ZB);assert(P.eq(G.ev(P,e,XX,ZZ,BB),P.sub(P.pow(a,q),a))&&P.eq(G.ev(P,e,XX,ZZ,ZB),P.C(0)),"Frobenius");stats.formalFrobeniusGateChecks+=2}
    const Z=F.map(v=>G.sub(one,G.pow(v,q-1))),pre=[one],suf=Array(F.length+1);for(let z of Z)pre.push(G.mul(pre.at(-1),z));suf[F.length]=one;for(let i=F.length-1;i>=0;i--)suf[i]=G.mul(Z[i],suf[i+1]);const J=pre.at(-1);
    const L=F.map((v,i)=>G.sub(zero,G.mul(frob(v),G.mul(pre[i],suf[i+1])))),M=U.map(v=>G.mul(J,v));let cache=new Map();
    function weighted(i){if(cache.has(i))return cache.get(i);let v=G.a[i],r;
      if(v.op==="x"||v.op==="c")r=[i,i,zero];else if(v.op==="y")r=[F[v.v],zero,L[v.v]];else if(v.op==="u")r=[B[v.v],zero,M[v.v]];else{let [a,b,d]=weighted(v.l),[a2,b2,d2]=weighted(v.r);r=v.op==="+"?[G.add(a,a2),G.add(b,b2),G.add(d,d2)]:v.op==="-"?[G.sub(a,a2),G.sub(b,b2),G.sub(d,d2)]:[G.mul(a,a2),G.mul(b,b2),G.add(G.mul(a,d2),G.mul(d,b2))]}
      cache.set(i,r);return r}
    const W=weighted(C)[2],JJ=G.ev(P,J,XX,ZZ,ZB);assert(P.eq(G.ev(P,W,XX,ZZ,BB),JJ)&&P.eq(G.ev(P,W,XX,ZZ,ZB),P.C(0)),"forward");stats.formalForwardIdentities+=2;
    const wp=G.ev(P,W,XX,ZZ,UU);assert([...wp.keys()].every(k=>{let e=k.split(",").map(Number);return e[2]+e[3]===1}),"linear U");stats.placeholderLinearityChecks++;
    let back=W;for(let i=0;i<F.length;i++)back=G.add(back,G.mul(Y[i],G.mul(G.pow(F[i],q-2),pre[i])));
    assert(P.eq(G.ev(P,back,XX,FF,BB),P.C(1))&&P.eq(G.ev(P,back,XX,ZZ,ZB),P.C(0)),"reverse");stats.formalReverseIdentities+=2;
    const cost=G.ops()-start;stats.emittedOps+=cost;stats.maxForwardRatio=Math.max(stats.maxForwardRatio,cost/(fEnd+pEnd+F.length+x.length));stats.finiteFieldCases++;
  }
  for(const p of [2,3,5,7])for(let k=1;k<=5;k++)for(let t=0;t<12;t++){
    let q=p**k,K=ring(q),P=poly(K,3),G=dag(K),one=G.c(1),zero=G.c(0),x=G.x(0),y=G.y(0),u=G.u(0),B=G.sub(G.mul(x,x),x),a=G.c(pick(q)),b=G.c(pick(q)),pp=G.c(p%q),F=G.add(one,G.mul(pp,G.add(G.mul(a,x),b)));
    const C=G.add(G.add(y,G.mul(pp,G.add(G.mul(y,y),G.mul(u,x)))),G.mul(pp,b));
    const C0=G.mul(pp,b),D=G.sub(C,C0),L=G.sub(one,G.pow(G.sub(one,D),k));
    const X=[P.V(0)], Y=[P.V(1)], U=[P.V(2)], Z=[P.C(0)], FF=[G.ev(P,F,X,Z,Z)], BB=[G.ev(P,B,X,Z,Z)];
    assert(P.eq(G.ev(P,L,X,Z,Z),P.C(0))&&P.eq(G.ev(P,L,X,FF,BB),P.C(1)),"nilpotent lift "+p+" "+k);stats.primePowerFormalProofs+=2;
    let Dlin=G.add(y,G.mul(pp,G.add(G.mul(a,y),G.mul(x,u))));
    let actual=G.add(F,G.mul(pp,G.add(G.mul(a,F),G.mul(x,B))));
    const H=G.mul(Dlin,G.geom(G.sub(one,actual),k)[1]);
    assert(P.eq(G.ev(P,H,X,FF,BB),P.C(1))&&P.eq(G.ev(P,H,X,Z,Z),P.C(0)),"linear lift");const HP=G.ev(P,H,X,Y,U);assert([...HP.keys()].every(e=>{let z=e.split(",").map(Number);return z[1]+z[2]===1}),"linear lift degree");stats.hilbertLiftFormalProofs+=3;stats.primePowerCases++;
  }
  function inv(a,m){a=(a%m+m)%m;let r=m,s=a,u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}assert(r===1n,"not unit");return(u%m+m)%m}
  for(const fs of [[[2,2],[3,1]],[[2,3],[3,2]],[[3,2],[5,1]],[[2,1],[3,1],[5,1]],[[2,2],[3,2],[5,1]]]){
    let mods=fs.map(([p,k])=>p**k),q=mods.reduce((a,b)=>a*b,1),K=ring(q),P=poly(K,1+fs.length),G=dag(K),one=G.c(1),zero=G.c(0),x=G.x(0),Y=mods.map((_,i)=>G.y(i));
    let es=mods.map(m=>Number(BigInt(q/m)*inv(BigInt(q/m),BigInt(m))%BigInt(q)));
    for(let t=0;t<16;t++){let F=fs.map(([p,k],i)=>G.mul(G.c(es[i]),G.add(one,G.mul(G.c(p),G.add(x,G.c(pick(q))))))),C=zero;
      fs.forEach(([p,k],i)=>{C=G.add(C,G.mul(G.c(es[i]),G.sub(one,G.pow(G.sub(one,Y[i]),k))))});
      let X=[P.V(0)],Z=Y.map(()=>P.C(0)),FF=F.map(v=>G.ev(P,v,X,Z,[]));assert(P.eq(G.ev(P,C,X,FF,[]),P.C(1))&&P.eq(G.ev(P,C,X,Z,[]),P.C(0)),"CRT");stats.crtFormalProofs+=2;stats.crtCases++}
  }
  for(const p0 of [2,3,5,7,11,17,31])for(let k=1;k<=32;k++){
    let p=BigInt(p0),m=p**BigInt(k),n=k-1,vals=Array.from({length:n+1},(_,j)=>inv(1n-p*BigInt(j),m)),row=vals.slice(),fac=1n,den=1n,max=-1,expected=-1,valuation=0;
    for(let d=0;d<=n;d++){
      if(d){fac*=BigInt(d);let z=d;while(z%p0===0){valuation++;z/=p0}}
      den=(den*(1n-p*BigInt(d)))%m;
      let c=((p**BigInt(d)*fac*inv(den,m))%m+m)%m;assert(row[0]===c,"finite difference exact");assert((c!==0n)===(d+valuation<k),"valuation");if(c!==0n)max=d;if(d+valuation<k)expected=d;
      row=row.slice(1).map((v,j)=>(v-row[j]+m)%m);stats.inverseCoefficientChecks++;
    }
    assert(max===expected&&max>=Math.floor((k-1)/2),"degree lower");if(p0>=k)assert(max===k-1,"large prime exact");stats.degreeFamilyChecks++;
    if(n<=10){let cube=Array.from({length:1<<n},(_,mask)=>vals[mask.toString(2).replaceAll("0","").length]);for(let j=0;j<n;j++)for(let a=0;a<cube.length;a++)if(a&(1<<j))cube[a]=(cube[a]-cube[a^(1<<j)]+m)%m;let dm=-1;for(let a=0;a<cube.length;a++)if(cube[a])dm=Math.max(dm,a.toString(2).replaceAll("0","").length);assert(dm===max,"Boolean Mobius");stats.booleanMobiusChecks+=cube.length}
  }
  assert((1-(1-2)**3)%8!==0,"unfixed zero lift");stats.negativeControls++;
  assert(3%2===1&&3%3===0,"non-nilpotent counterexample");stats.negativeControls++;
  return {seedInitial:260262,seedFinal:seed,...stats,passed:true}
})(), null, 2));
