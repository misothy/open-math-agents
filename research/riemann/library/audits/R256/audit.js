// R256 actual bounded-occurrence Hamiltonian-cycle compiler and formal-coefficient audit.
function auditR256(){
 let seed=256;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},ck=(x,m)=>{if(!x)throw Error(m)};
 function compiler(n){
  let G=Array.from({length:n*n},(_,i)=>({op:"in",i}));const node=(op,...a)=>{G.push({op,a});return G.length-1};
  const AND=(a,b)=>node("and",a,b),OR=(a,b)=>node("or",a,b),NOT=a=>node("not",a),con=b=>node("const",b);
  function fold(xs,op,unit){if(!xs.length)return con(unit);return xs.reduce(op)}
  const one=xs=>{let seen=con(0),good=con(1);for(let b of xs){good=AND(good,NOT(AND(seen,b)));seen=OR(seen,b)}return AND(good,seen)};
  let checks=[];for(let i=0;i<n;i++){checks.push(one(Array.from({length:n},(_,j)=>i*n+j)));checks.push(one(Array.from({length:n},(_,j)=>j*n+i)))}
  let reach=Array.from({length:n},(_,i)=>con(i===0?1:0));
  for(let k=1;k<n;k++){let prev=reach;reach=Array.from({length:n},(_,j)=>OR(prev[j],fold(Array.from({length:n},(_,i)=>AND(prev[i],i*n+j)),OR,0)))}
  let out=fold([...checks,...reach],AND,1);
  // Fanout tree: every original output feeds at most two uses, each port
  // is a literal reference; copy nodes are separate deterministically defined bits.
  let use=G.map(()=>[]);for(let i=n*n;i<G.length;i++)if(G[i].op!=="const")G[i].a.forEach((v,j)=>use[v].push([i,j]));
  let actual=Array.from({length:n*n},(_,i)=>({op:"in",i})),refs=Array.from({length:G.length},()=>[]),map=Array(G.length);
  const emit=(op,a)=>{actual.push({op,a});return actual.length-1};
  function fan(v,targets){if(targets.length<=2){for(let [i,j] of targets)refs[i][j]=v;return}let k=Math.ceil(targets.length/2);for(let part of [targets.slice(0,k),targets.slice(k)]){if(part.length===1){let [i,j]=part[0];refs[i][j]=v}else fan(emit("copy",[v]),part)}}
  for(let i=0;i<G.length;i++){let g=G[i];map[i]=g.op==="in"?i:emit(g.op,g.op==="const"?g.a:refs[i]);fan(map[i],use[i])}
  let H=actual.length,V=n*n,u=2*H+V+1,visible=i=>2*H+i+1,base=i=>i+1,dual=i=>H+i+1,F=[];
  for(let i=V;i<H;i++){let {op,a}=actual[i],z=base(i),x=base(a[0]),y=base(a[1]);if(op==="const")F.push([a[0]?z:-z]);if(op==="copy")F.push([-x,z],[x,-z]);if(op==="not")F.push([x,z],[-x,-z]);if(op==="and")F.push([-x,-y,z],[x,-z],[y,-z]);if(op==="or")F.push([x,y,-z],[-x,z],[-y,z])}
  F.push([base(map[out])]);let verifier=F.length;
  for(let i=0;i<H;i++)F.push([base(i),dual(i)],[-base(i),-dual(i)]);
  for(let i=0;i<V;i++)F.push([-base(i),visible(i)]);
  const prefix=F.length;F.push([u],[-u]);
  // repeated inputs can cause repeated literals in a clause; normalize.
  F=F.map(c=>[...new Set(c)]);
  const occ=Array(u+1).fill(0);for(let c of F){ck(c.length<=3&&!c.some(x=>c.includes(-x)),"clause width and non-tautology");for(let x of c)occ[Math.abs(x)]++}
  ck(Math.max(...occ)<=10,"occurrence bound");
  function assign(B,Vmask,U=0){let a=Array(u+1).fill(0);for(let i=0;i<V;i++)a[base(i)]=(B>>>i)&1;for(let i=V;i<H;i++){let {op,a:args}=actual[i],x=a[base(args[0])],y=a[base(args[1])];a[base(i)]=op==="const"?args[0]:op==="copy"?x:op==="not"?1-x:op==="and"?x&y:x|y}for(let i=0;i<H;i++)a[dual(i)]=1-a[base(i)];for(let i=0;i<V;i++)a[visible(i)]=(Vmask>>>i)&1;a[u]=U;return a}
  const sat=(c,a)=>c.some(x=>a[Math.abs(x)]===(x>0?1:0));
  return {H,V,u,F,verifier,prefix,assign,sat,maxOcc:Math.max(...occ)};
 }
 function hamilton(n,B){let p=[];for(let i=0;i<n;i++){let js=[];for(let j=0;j<n;j++)if((B>>>(i*n+j))&1)js.push(j);if(js.length!==1)return false;p.push(js[0])}if(new Set(p).size!==n)return false;let seen=new Set(),j=0;while(!seen.has(j)){seen.add(j);j=p[j]}return j===0&&seen.size===n}
 function cycleMasks(n){let out=[];function go(path,left){if(!left.length){let b=0;for(let i=0;i<n;i++)b|=1<<(path[i]*n+path[(i+1)%n]);out.push(b);return}for(let i of left)go([...path,i],left.filter(j=>j!==i))}go([0],Array.from({length:n-1},(_,i)=>i+1));return out}
 const fields=[{name:"F3",add:(a,b)=>(a+b)%3,neg:a=>(3-a)%3,mul:(a,b)=>a*b%3,alpha:2},{name:"F5",add:(a,b)=>(a+b)%5,neg:a=>(5-a)%5,mul:(a,b)=>a*b%5,alpha:2},{name:"F4",add:(a,b)=>a^b,neg:a=>a,mul:(a,b)=>{let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7}return r},alpha:2}];
 let verifierChecks=0,modelChecks=0,firstChecks=0,coefficientChecks=0,pairChecks=0,auxFlipChecks=0,booleanCoeffChecks=0,negative=0,cases=[];
 for(let n=1;n<=4;n++){
  let C=compiler(n),M=(1<<C.V)-1,cycles=cycleMasks(n),S=new Set(cycles),counts=Array(M+1).fill(0);
  for(let b=0;b<=M;b++){let a=C.assign(b,M);let ok=C.F.slice(0,C.verifier).every(c=>C.sat(c,a));ck(ok===hamilton(n,b)&&ok===S.has(b),"verifier exact");verifierChecks++}
  for(let b of cycles){let free=M^b;for(let s=free;;s=(s-1)&free){let v=b|s,a=C.assign(b,v);ck(C.F.slice(0,C.prefix).every(c=>C.sat(c,a)),"accepted model");counts[v]++;modelChecks++;if(modelChecks<=2000){ck(C.F.findIndex(c=>!C.sat(c,a))===C.prefix,"first false");firstChecks++}if(!s)break}
   let a=C.assign(b,M);for(let i=C.V+1;i<=2*C.H;i++){a[i]^=1;ck(!C.F.slice(0,C.prefix).every(c=>C.sat(c,a)),"unique extension");a[i]^=1;auxFlipChecks++}
  }
  for(let k=0;k<200;k++){let b=rnd(M+1),v=rnd(M+1),a=C.assign(b,v);ck(C.F.slice(0,C.prefix).every(c=>C.sat(c,a))===(S.has(b)&&!(b&~v)),"negative");negative++}
  for(let F of fields){let {add,neg,mul,alpha}=F,comp=add(1,neg(alpha)),pair=mul(alpha,comp),factor=1;ck(pair!==0,"pair nonzero");for(let i=0;i<C.H;i++)factor=mul(factor,pair);let inv=1;while(mul(inv,factor)!==1)inv++;let c=counts.map(k=>{let v=0;for(let j=0;j<k;j++)v=add(v,factor);return mul(inv,v)});for(let i=0;i<C.V;i++)for(let m=0;m<=M;m++)if(m&(1<<i))c[m]=add(c[m],neg(c[m^(1<<i)]));for(let m=0;m<=M;m++){ck(c[m]===(S.has(m)?1:0),"HC coefficient");coefficientChecks++}for(let b=0;b<2;b++){ck(mul(b?alpha:comp,b?comp:alpha)===pair,"complement identity");pairChecks++}}
  // F2 coefficient in t^H of (t(1-t))^H is one.
  let c=counts.map(k=>k&1);for(let i=0;i<C.V;i++)for(let m=0;m<=M;m++)if(m&(1<<i))c[m]^=c[m^(1<<i)];for(let m=0;m<=M;m++){ck(c[m]===(S.has(m)?1:0),"F2 coefficient");coefficientChecks++}
  // Boolean-evaluation shortcut: for any j overwrite the clause variables with
  // its unique falsifying pattern. Compare with direct enumeration of nonzero
  // Bernstein summands over the clause variables only (others forced by input).
  for(let k=0;k<30;k++){let a=C.assign(rnd(M+1),rnd(M+1),rnd(2));for(let j=0;j<C.F.length;j++){let cl=C.F[j],b=a.slice();for(let x of cl)b[Math.abs(x)]=x<0?1:0;let fast=C.F.slice(0,j).every(c=>C.sat(c,b))?1:0,slow=0;for(let m=0;m<(1<<cl.length);m++){let e=a.slice();cl.forEach((x,i)=>e[Math.abs(x)]=(m>>i)&1);if(C.F.findIndex(c=>!C.sat(c,e))===j)slow++}ck(fast===slow,"Boolean coefficient shortcut");booleanCoeffChecks++}}
  cases.push({n,hidden:C.H,pairedHidden:2*C.H,variables:C.u,clauses:C.F.length,maxOcc:C.maxOcc,cycles:cycles.length,models:counts.reduce((s,c)=>s+c,0)})
 }
 return {seed,cases,verifierChecks,modelChecks,firstChecks,coefficientChecks,pairChecks,auxFlipChecks,booleanCoeffChecks,negative};
}
console.log(JSON.stringify(auditR256(),null,2));
