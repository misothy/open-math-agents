// R250 independent exact audit, Node.js (no dependencies).
function audit(){
 let seed=250, cases=0, selections=0, rup=0, certificates=0, reverse=0, maxocc=0, optimum=0, counterexamples=0;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 function compile(n,gates,out){
  let next=0,F=[],p=[],cert=[],node=[],uses=[];
  const fresh=()=>++next, add=(...c)=>F.push(c), imp=(a,b)=>add(-a,b);
  for(let i=0;i<n;i++){
   let P=fresh(),a=fresh(),s=fresh(),u=fresh(),v=fresh(),x=fresh();
   p.push(P);cert.push([F.length,F.length+1,a]);add(P,a);add(P,-a);
   imp(P,s);imp(s,u);imp(s,v);add(-u,-v,x);node.push(x);uses.push([]);
  }
  for(const [op,a,b] of gates){
   let A=fresh(),B=fresh(),x=fresh();uses[a].push(A);uses[b].push(B);
   if(op===0)add(-A,-B,x);else{imp(A,x);imp(B,x)}
   node.push(x);uses.push([]);
  }
  const sink=fresh();uses[out].push(sink);add(-sink);
  function fan(source,dests){
   if(!dests.length)return;
   if(dests.length===1){imp(source,dests[0]);return}
   const root=fresh();imp(source,root);
   const mid=dests.length>>1;
   fan(root,dests.slice(0,mid));fan(root,dests.slice(mid));
  }
  node.forEach((v,i)=>fan(v,uses[i]));
  return {F,p,cert,next};
 }
 function evalCircuit(n,gates,out,mask){
  const v=Array.from({length:n},(_,i)=>!!(mask&(1<<i)));
  for(const [op,a,b] of gates)v.push(op===0?v[a]&&v[b]:v[a]||v[b]);return v[out];
 }
 function up(F,units){
  const a=new Set(units);
  for(const x of a)if(a.has(-x))return true;
  let changed=true;
  while(changed){changed=false;for(const c of F){
   if(c.some(x=>a.has(x)))continue;
   const rest=c.filter(x=>!a.has(-x));
   if(!rest.length)return true;
   if(rest.length===1&&!a.has(rest[0])){a.add(rest[0]);changed=true}
  }}
  return false;
 }
 // Synchronous, literal-indexed monotone AND/OR unrolling, independent of UP scan.
 function reverseEval(F,units,N){
  const at=x=>2*(Math.abs(x)-1)+(x<0?1:0);
  let v=Array(2*N).fill(false);for(const x of units)v[at(x)]=true;
  for(let t=0;t<2*N;t++){
   const w=v.slice();
   for(const c of F)for(const l of c)
    if(c.every(a=>a===l||v[at(-a)]))w[at(l)]=true;
   v=w;
  }
  return F.some(c=>c.every(a=>v[at(-a)]))||Array.from({length:N},(_,i)=>v[2*i]&&v[2*i+1]).some(Boolean);
 }
 const check=(b,m)=>{if(!b)throw Error(m)};
 function run(n,gates,out){
  cases++;const {F,p,cert,next}=compile(n,gates,out);
  const occ=Array(next+1).fill(0);
  for(const c of F){check(c.length<=3&&new Set(c).size===c.length,"clause");for(const l of c)occ[Math.abs(l)]++}
  maxocc=Math.max(maxocc,...occ);check(Math.max(...occ)<=3,"occurrence");
  for(let i=0;i<n;i++){
   check(up(F,[-p[i]]),"RUP");rup++;
   const [a,b,x]=cert[i],C=F[a],D=F[b];
   const resolvent=[...new Set([...C.filter(l=>l!==x),...D.filter(l=>l!==-x)])];
   check(C.includes(x)&&D.includes(-x)&&resolvent.length===1&&resolvent[0]===p[i],"certificate");certificates++;
  }
  let best=Infinity,best2=Infinity;
  for(let mask=0;mask<1<<n;mask++){
   const units=p.filter((_,i)=>mask&(1<<i)), exp=evalCircuit(n,gates,out,mask), got=up(F,units);
   check(exp===got,"forward");selections++;
   check(reverseEval(F,units,next)===exp,"reverse");reverse++;
   if(exp)best=Math.min(best,units.length);if(got)best2=Math.min(best2,units.length);
  }
  check(best===best2&&Number.isFinite(best),"optimum");optimum++;
  check(up(F,p),"full union");
 }
 for(let n=1;n<=4;n++){
  for(let o=0;o<n;o++)run(n,[],o);
  for(let op=0;op<2;op++)for(let a=0;a<n;a++)for(let b=0;b<n;b++){
   run(n,[[op,a,b]],n);
   for(let op2=0;op2<2;op2++)for(let c=0;c<=n;c++)for(let d=0;d<=n;d++)run(n,[[op,a,b],[op2,c,d]],n+1);
  }
 }
 for(let t=0;t<160;t++){
  const n=2+rand(5),g=[];for(let j=0;j<1+ t%17;j++){const v=n+j;g.push([rand(2),rand(v),rand(v)])}
  run(n,g,n+g.length-1);
 }
 // Without guard, backwards propagation incorrectly refutes a false circuit.
 check(up([[1,2],[1,-2],[-1,3],[-3]],[])===true,"unguarded counterexample");counterexamples++;
 // Independent random general CNF inverse (including empty clauses and units).
 let generic=0;
 for(let t=0;t<200;t++){
  const n=1+rand(6),F=[];
  for(let j=0;j<t%9;j++){const c=[];for(let k=0;k<(j+t)%4;k++){const a=1+rand(n);if(!c.some(x=>Math.abs(x)===a))c.push(rand(2)?a:-a)}F.push(c)}
  for(let m=0;m<1<<n;m++){const u=Array.from({length:n},(_,i)=>i+1).filter((_,i)=>m&(1<<i));check(up(F,u)===reverseEval(F,u,n),"generic reverse");generic++}
 }
 return {seed:250,cases,selections,rup,certificates,reverse,generic,maxocc,optimum,counterexamples};
}
console.log(JSON.stringify(audit(), null, 2));
