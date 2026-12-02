// R256 bounded-occurrence disjoint-subgraph projection audit.
function auditSignedDS(){
 const ck=(b,m)=>{if(!b)throw Error(m)};let state=2561;const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n};
 let selectors=0,negative=0,models=0,first=0,copyFlips=0,coefficients=0,polynomialCases=0,booleanChecks=0,cases=[];
 const fields=[{name:"F3",add:(a,b)=>(a+b)%3,neg:a=>(3-a)%3,mul:(a,b)=>a*b%3,alpha:2},{name:"F5",add:(a,b)=>(a+b)%5,neg:a=>(5-a)%5,mul:(a,b)=>a*b%5,alpha:2},{name:"F4",add:(a,b)=>a^b,neg:a=>a,mul:(a,b)=>{let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7}return r},alpha:2}];
 for(let n=1;n<=5;n++){
  let edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);let m=n+edges.length,limit=1<<m,orig=[];
  for(let k=0;k<edges.length;k++){let [i,j]=edges[k];orig.push([-(n+k+1),-(i+1)],[-(n+k+1),-(j+1)])}
  let H=0,copy=Array.from({length:m},()=>[]),which=[],F=[];
  const fresh=i=>{let id=++H;copy[i].push(id);which[id]=i;return id};
  for(let c of orig)F.push(c.map(l=>-fresh(-l-1)));
  const sel=Array.from({length:m},(_,i)=>fresh(i));
  let verifier=F.length;
  for(let a of copy)for(let k=0;k<a.length;k++){let x=a[k],y=a[(k+1)%a.length];F.push([-x,-(H+x)],[H+x,y])}
  for(let i=0;i<m;i++)F.push([-sel[i],2*H+i+1]);
  let prefix=F.length,u=2*H+m+1;F.push([u],[-u]);
  let occ=Array(u+1).fill(0);for(let c of F){ck(c.length<=2&&new Set(c.map(Math.abs)).size===c.length,"syntax");for(let l of c)occ[Math.abs(l)]++}
  ck(Math.max(...occ)<=3&&H===n+5*edges.length,"size");
  let sat=(c,a)=>c.some(x=>a[Math.abs(x)]===(x>0?1:0));
  function assign(b,v){let a=Array(u+1).fill(0);for(let i=1;i<=H;i++){a[i]=(b>>which[i])&1;a[H+i]=1-a[i]}for(let i=0;i<m;i++)a[2*H+i+1]=(v>>i)&1;return a}
  const good=b=>edges.every(([i,j],k)=>!((b>>(n+k))&1)||(!((b>>i)&1)&&!((b>>j)&1)));
  let direct=Array(limit).fill(0),accepted=[];
  for(let b=0;b<limit;b++){
   let a=assign(b,limit-1),ok=F.slice(0,verifier).every(c=>sat(c,a));ck(ok===good(b),"actual verifier");selectors++;
   if(ok){direct[b]=1;accepted.push(b)}
  }
  // Exhaustively enumerate each group's local 2k hidden assignments for n<=5.
  // A satisfying signed cycle has exactly two models, both balanced.
  let cycleModels=0,cycleAssignments=0;
  for(let a of copy){let k=a.length,N=1<<(2*k),count=0;for(let mask=0;mask<N;mask++){let ok=true,ones=0;for(let j=0;j<k;j++){let p=(mask>>j)&1,d=(mask>>(k+j))&1,next=(mask>>((j+1)%k))&1;ones+=p+d;if((p&&d)||(!d&&!next))ok=false}if(ok){ck(ones===k,"balanced cycle");count++;cycleModels++}cycleAssignments++}ck(count===2,"two cycle models")}
  // independently enumerate A subset and B subset of edges wholly outside A.
  let exp=new Set();for(let A=0;A<(1<<n);A++){let free=0;for(let k=0;k<edges.length;k++){let [i,j]=edges[k];if(!(A&(1<<i))&&!(A&(1<<j)))free|=1<<(n+k)}for(let B=free;;B=(B-1)&free){exp.add(A|B);if(!B)break}}
  ck(exp.size===accepted.length&&accepted.every(b=>exp.has(b)),"DS monomials");
  let zeta=direct.slice();for(let i=0;i<m;i++)for(let s=0;s<limit;s++)if(s&(1<<i))zeta[s]+=zeta[s^(1<<i)];
  if(n<=3){let count=Array(limit).fill(0);for(let b=0;b<limit;b++)for(let v=0;v<limit;v++){let a=assign(b,v),ok=F.slice(0,prefix).every(c=>sat(c,a));ck(ok===(good(b)&&!(b&~v)),"actual prefix");if(ok){count[v]++;models++;ck(F.findIndex(c=>!sat(c,a))===prefix,"first");first++}}ck(count.every((x,i)=>x===zeta[i]),"independent counts")}
  for(let k=0;k<300;k++){let b=rand(limit),v=rand(limit),a=assign(b,v);ck(F.slice(0,prefix).every(c=>sat(c,a))===(good(b)&&!(b&~v)),"sample prefix");negative++}
  for(let b of accepted.slice(0,Math.min(accepted.length,100))){let a=assign(b,limit-1);for(let i=1;i<=H;i++){a[i]^=1;a[H+i]^=1;let ok=F.slice(0,prefix-m).every(c=>sat(c,a));if(copy[which[i]].length>1)ck(!ok,"cycle forces equal");a[i]^=1;a[H+i]^=1;copyFlips++}}
  for(let field of fields){let {add,neg,mul,alpha}=field,pair=mul(alpha,add(1,neg(alpha))),w=1;for(let i=0;i<H;i++)w=mul(w,pair);let inv=1;while(mul(inv,w)!==1)inv++;
   // Weighted zeta transform, then normalize and invert independently.
   let p=direct.map(b=>mul(b,w));for(let i=0;i<m;i++)for(let s=0;s<limit;s++)if(s&(1<<i))p[s]=add(p[s],p[s^(1<<i)]);p=p.map(a=>mul(a,inv));
   for(let i=0;i<m;i++)for(let s=0;s<limit;s++)if(s&(1<<i))p[s]=add(p[s],neg(p[s^(1<<i)]));
   for(let s=0;s<limit;s++){ck(p[s]===(exp.has(s)?1:0),"DS coefficient");coefficients++}polynomialCases++;
  }
  let f2=zeta.map(x=>x&1);for(let i=0;i<m;i++)for(let s=0;s<limit;s++)if(s&(1<<i))f2[s]^=f2[s^(1<<i)];for(let s=0;s<limit;s++){ck(f2[s]===direct[s],"F2 extracted coefficient");coefficients++}polynomialCases++;
  for(let t=0;t<20;t++){let a=assign(rand(limit),rand(limit));for(let j=0;j<F.length;j++){let cl=F[j],b=a.slice();for(let x of cl)b[Math.abs(x)]=x<0?1:0;let fast=F.slice(0,j).every(c=>sat(c,b))?1:0,slow=0;for(let k=0;k<(1<<cl.length);k++){let e=a.slice();cl.forEach((l,i)=>e[Math.abs(l)]=(k>>i)&1);if(F.findIndex(c=>!sat(c,e))===j)slow++}ck(fast===slow,"Boolean coefficient");booleanChecks++}}
  cases.push({n,visible:m,hidden:H,variables:u,clauses:F.length,maxOccurrence:Math.max(...occ),DSmonomials:accepted.length,cycleModels,cycleAssignments})
 }
 return {initialSeed:2561,cases,selectors,negative,models,first,copyFlips,coefficients,polynomialCases,booleanChecks}
}
console.log(JSON.stringify(auditSignedDS(),null,2));
