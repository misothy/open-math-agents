// R253 formal-polynomial differential audit (Node.js).
function auditR253(){
 let seed=253;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},ck=(x,m)=>{if(!x)throw Error(m)};
 let cases=0,sourceOps=0,emittedOps=0,zeroChecks=0,identityChecks=0,linearChecks=0,coeffChecks=0,depthChecks=0,substitutionChecks=0,largeDegreeCases=0;
 const dim=4,zeroKey=Array(dim).fill(0).join(",");
 function ring(q){
  const mod=x=>((x%q)+q)%q;
  const con=a=>{a=mod(a);return a?new Map([[zeroKey,a]]):new Map()};
  const variable=i=>{let e=Array(dim).fill(0);e[i]=1;return new Map([[e.join(","),1]])};
  const add=(a,b,sgn=1)=>{let r=new Map(a);for(let [k,v] of b){let c=mod((r.get(k)||0)+sgn*v);if(c)r.set(k,c);else r.delete(k)}return r};
  const mul=(a,b)=>{let r=new Map();for(let [ka,va] of a)for(let [kb,vb] of b){let e=ka.split(",").map((x,i)=>+x+ +kb.split(",")[i]).join(","),c=mod((r.get(e)||0)+va*vb);if(c)r.set(e,c);else r.delete(e)}return r};
  const eq=(a,b)=>a.size===b.size&&[...a].every(([k,v])=>b.get(k)===v);
  function subst(a,vs){let r=con(0);for(let [k,v] of a){let e=k.split(",").map(Number),term=con(v);for(let i=0;i<dim;i++){let p=vs[i],d=e[i];while(d){if(d%2)term=mul(term,p);d=Math.floor(d/2);if(d)p=mul(p,p)}}r=add(r,term)}return r}
  return {con,variable,add,mul,eq,subst,mod}
 }
 function compile(src,out,axioms){
  // Nodes 0,1 base variables, 2,3 fresh placeholder inputs, then axiom DAG.
  const g=axioms.map(x=>x.slice()),dep=g.map(x=>x[0]==="y"?1:0),depth=g.map((x,i)=>["+","-","*"].includes(x[0])?1+Math.max(depthTmp(x[1]),depthTmp(x[2])):0);
  // Compute depths separately to avoid temporal dependency; array above replaced below.
  function depthTmp(i){let [op,a,b]=g[i];return ["+","-","*"].includes(op)?1+Math.max(depthTmp(a),depthTmp(b)):0}
  for(let i=0;i<g.length;i++)if(["+","-","*"].includes(g[i][0]))dep[i]=g[i][0]==="*"?dep[g[i][1]]+dep[g[i][2]]:Math.max(dep[g[i][1]],dep[g[i][2]]);
  let z=g.length;g.push(["c",0]);dep.push(0);depth.push(0);
  function emit(op,a,b){let i=g.length;g.push([op,a,b]);dep.push(op==="*"?dep[a]+dep[b]:Math.max(dep[a],dep[b]));depth.push(1+Math.max(depth[a],depth[b]));return i}
  const triple=[],costBefore=g.length;
  for(let i=0;i<src.length;i++){
   let [op,a,b]=src[i];
   if(op==="x")triple.push([a,a,z]);
   else if(op==="y")triple.push([6+a, z, 2+a]);
   else if(op==="c"){let id=g.length;g.push([op,a]);dep.push(0);depth.push(0);triple.push([id,id,z]);}
   else{let [a1,a0,ad]=triple[a],[b1,b0,bd]=triple[b],u=emit(op,a1,b1),v=emit(op,a0,b0),d;
    if(op==="*")d=emit("+",emit("*",a1,bd),emit("*",b0,ad));
    else d=emit(op,ad,bd);
    triple.push([u,v,d]);
   }
  }
  return {g,triple,out:triple[out][2],dep,depth,costBefore}
 }
 const axioms=[["x",0],["x",1],["y",0],["y",1],["*",0,0],["*",1,1],["-",4,0],["-",5,1]];
 function evaluate(g,R,vs){let r=[];for(let [op,a,b] of g)r.push(op==="x"?vs[a]:op==="y"?vs[2+a]:op==="c"?R.con(a):op==="*"?R.mul(r[a],r[b]):R.add(r[a],r[b],op==="-"?-1:1));return r}
 function run(q,src,out){
  let R=ring(q),vs=Array.from({length:dim},(_,i)=>R.variable(i)),A=evaluate(axioms,R,vs),F=[vs[0],vs[1],A[6],A[7]],Z=[vs[0],vs[1],R.con(0),R.con(0)];
  let a=evaluate(src,R,F),b=evaluate(src,R,Z),compiled=compile(src,out,axioms),r=evaluate(compiled.g,R,vs),actual=r[compiled.out];
  let ss=src.filter(x=>["+","-","*"].includes(x[0])),mul=ss.filter(x=>x[0]==="*").length;
  let emitted=compiled.g.slice(compiled.costBefore).filter(x=>["+","-","*"].includes(x[0])).length;
  ck(emitted===3*ss.length+2*mul,"exact size");
  let d=[];for(let [op,x,y] of src)d.push(["+","-","*"].includes(op)?1+Math.max(d[x],d[y]):0);
  for(let i=0;i<src.length;i++){let [u,v,w]=compiled.triple[i];
   ck(R.eq(r[u],a[i])&&R.eq(r[v],b[i]),"endpoint");
   ck(R.eq(R.subst(r[w],F),R.add(a[i],b[i],-1)),"substitution");identityChecks++;
   ck(R.eq(R.subst(r[w],Z),R.con(0)),"zero");zeroChecks++;
   ck(compiled.dep[w]<=1&&[...r[w]].every(([k])=>k.split(",").slice(2).reduce((s,x)=>s+Number(x),0)===1),"linear");linearChecks++;
   ck(compiled.depth[w]<=2*d[i]+2,"depth");depthChecks++;
  }
  // Recover all coefficients independently, with direct zero/one specialization.
  let c=Array.from({length:2},(_,i)=>R.subst(actual,[vs[0],vs[1],R.con(i===0?1:0),R.con(i===1?1:0)]));
  ck(R.eq(actual,R.add(R.mul(vs[2],c[0]),R.mul(vs[3],c[1]))),"coefficients");coeffChecks++;
  // Arbitrary linear certificate maps substituted into the already-linear output.
  let h0=R.add(R.mul(vs[0],vs[2]),vs[3]),h1=R.mul(R.add(vs[0],vs[1]),vs[3]);
  let comp=R.subst(actual,[vs[0],vs[1],h0,h1]);
  ck([...comp].every(([k])=>k.split(",").slice(2).reduce((s,x)=>s+Number(x),0)===1),"composition linear");
  ck(R.eq(R.subst(comp,Z),R.con(0)),"composition zero");substitutionChecks++;
  sourceOps+=ss.length;emittedOps+=emitted;cases++;
 }
 for(let q of [2,3,5,6,7])for(let t=0;t<100;t++){
  let g=[["x",0],["x",1],["y",0],["y",1],["c",1],["c",q-1]],d=Array(6).fill(1);
  for(let j=0;j<12;j++){let op=["+","-","*"][rnd(3)],a=rnd(g.length),b=rnd(g.length);if(op==="*"&&d[a]+d[b]>12)op="+";g.push([op,a,b]);d.push(op==="*"?d[a]+d[b]:Math.max(d[a],d[b]))}
  run(q,g,g.length-1)
 }
 // Huge formal degree: shared repeated squaring, no expansion or numerical proof claim.
 for(let k of [10,100,1000]){
  let s=[["y",0]];for(let j=0;j<k;j++)s.push(["*",j,j]);let c=compile(s,s.length-1,axioms);
  ck(c.g.slice(c.costBefore).filter(x=>x[0]==="*"||x[0]==="+").length===5*k,"repeated square size");ck(c.dep[c.out]===1,"repeated square linear");largeDegreeCases++;
 }
 return {seed:253,cases,sourceOps,emittedOps,zeroChecks,identityChecks,linearChecks,coeffChecks,depthChecks,substitutionChecks,largeDegreeCases};
}
console.log(JSON.stringify(auditR253(),null,2));
