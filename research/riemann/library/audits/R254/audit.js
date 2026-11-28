// R254 exact canonical projection and bounded-occurrence CNF audit.
function auditR254(){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 let seed=254;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 function compile(n){
  let m=n*n,L=m,next=2*m,clauses=[],lines=[];
  const add=(...c)=>clauses.push(c),b=(i,j)=>m+i*n+j+1,v=(i,j)=>i*n+j+1;
  for(let mode=0;mode<2;mode++)for(let i=0;i<n;i++){
   let p=Array.from({length:n+1},()=>++next),bs=Array.from({length:n},(_,j)=>mode===0?b(i,j):b(j,i));
   add(-p[0]);add(p[n]);
   for(let j=0;j<n;j++){let a=p[j],z=p[j+1],x=bs[j];add(-a,z);add(-x,z);add(a,x,-z);add(-a,-x)}
   lines.push({p,bs})
  }
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)add(-b(i,j),v(i,j));
  const A=clauses.length,u=++next;add(u);add(-u);
  return {m,L:next-1-m,next,clauses,A,u,lines}
 }
 function checkA(c,a){return c.clauses.slice(0,c.A).every(d=>d.some(x=>a[Math.abs(x)]===(x>0?1:0)))}
 function extend(c,B,V){
  let a=Array(c.next+1).fill(0);for(let i=0;i<c.m;i++){a[i+1]=(V>>i)&1;a[c.m+i+1]=(B>>i)&1}
  for(let {p,bs} of c.lines)for(let j=0;j<bs.length;j++)a[p[j+1]]=a[p[j]]|a[bs[j]];
  return a
 }
 function valid(n,B,V){
  if(B&~V)return false;
  for(let i=0;i<n;i++){let r=0,c=0;for(let j=0;j<n;j++){r+=(B>>(i*n+j))&1;c+=(B>>(j*n+i))&1}if(r!==1||c!==1)return false}
  return true
 }
 function permMasks(n){let out=[];function go(i,used,m){if(i===n){out.push(m);return}for(let j=0;j<n;j++)if(!(used&(1<<j)))go(i+1,used|(1<<j),m|(1<<(i*n+j)))}go(0,0,0);return out}
 function mod(x,q){return ((x%q)+q)%q}
 function pow(a,n,q){let z=1;while(n-- >0)z=mod(z*a,q);return z}
 let cases=[],validity=0,accepted=0,uniqueChecks=0,fullAssignmentChecks=0,firstViolationChecks=0,coefficientChecks=0,polynomialIdentities=0,negative=0,maxOcc=0;
 for(let n=1;n<=4;n++){
  let C=compile(n),{m,L,next,clauses,A,u}=C,M=(1<<m)-1,occ=Array(next+1).fill(0);
  ck(L===3*n*n+2*n&&next===4*n*n+2*n+1&&A===9*n*n+4*n,"size");
  for(let c of clauses){ck(c.length<=3&&new Set(c.map(Math.abs)).size===c.length,"width");for(let x of c)occ[Math.abs(x)]++}
  maxOcc=Math.max(maxOcc,...occ);ck(Math.max(...occ)<=7,"occurrence");
  const P=permMasks(n),counts=Array(M+1).fill(0);
  if(n<=3){
   for(let B=0;B<=M;B++)for(let V=0;V<=M;V++){
    const a=extend(C,B,V),got=checkA(C,a),exp=valid(n,B,V);ck(got===exp,"CNF equivalence");validity++;
    if(got){counts[V]++;accepted++;ck(clauses.findIndex(d=>!d.some(x=>a[Math.abs(x)]===(x>0?1:0)))===A,"first clause");firstViolationChecks++;
     // Every individual prefix bit flip breaks some defining clause.
     for(let j=2*m+1;j<u;j++){a[j]^=1;ck(!checkA(C,a),"unique prefix bit");a[j]^=1;uniqueChecks++}
    }
   }
  }else{
   for(let B of P){let free=M^B;for(let s=free;;s=(s-1)&free){let V=B|s,a=extend(C,B,V);ck(checkA(C,a),"valid large");counts[V]++;accepted++;validity++;if(s===0)break}}
   for(let k=0;k<2000;k++){let B=rnd(M+1),V=rnd(M+1);ck(checkA(C,extend(C,B,V))===valid(n,B,V),"negative sample");negative++}
  }
  // Completely independent enumeration of actual assignments for n=1,2.
  if(n<=2){
   const actual=Array(M+1).fill(0),limit=2**(u-1);
   const CM=clauses.slice(0,A).map(c=>{let p=0,z=0;for(let x of c)if(x>0)p|=1<<(x-1);else z|=1<<(-x-1);return [p,z]});
   for(let a=0;a<limit;a++){if(CM.every(([p,z])=>(a&p)!==0||((~a)&z)!==0))actual[a&M]++;fullAssignmentChecks++}
   ck(actual.every((x,i)=>x===counts[i]),"independent complete models");
  }
  // Multilinear coefficients by Mobius transform of Bernstein basis values.
  // Hidden-variable specialization is 2^{-L}; placeholder is 2^L.
  for(let q of [3,5,7,11]){
   let c=pow(2,L,q),half=(q+1)/2,scale=pow(half,L,q);ck(mod(c*scale,q)===1,"scale");
   let coefficients=counts.map(x=>mod(x*scale*c,q));
   for(let i=0;i<m;i++)for(let S=0;S<=M;S++)if(S&(1<<i))coefficients[S]=mod(coefficients[S]-coefficients[S^(1<<i)],q);
   let E=new Set(P);
   for(let S=0;S<=M;S++){ck(coefficients[S]===(E.has(S)?1:0),"permanent formal coefficients");coefficientChecks++}
   polynomialIdentities++;
  }
  // Reordering contradictory units first makes the canonical proof trivial.
  // For n=1 actually enumerate every assignment and compute exact canonical coefficient
  // on all variables in F3 and F5 (not merely Boolean values of the certificate).
  if(n===1)for(let q of [3,5])for(let order of [clauses,[clauses[A],clauses[A+1],...clauses.slice(0,A)]]){
   const M2=(1<<next)-1,coeff=order.map(()=>Array(M2+1).fill(0)),factors=order.map(c=>c.reduce((x,a)=>x|(1<<(Math.abs(a)-1)),0));
   for(let a=0;a<=M2;a++){let j=order.findIndex(c=>c.every(x=>!!(a&(1<<(Math.abs(x)-1)))!==(x>0)));ck(j>=0,"unsat");let keep=M2^factors[j],ones=a&keep,zeros=keep^ones;
    for(let s=zeros;;s=(s-1)&zeros){coeff[j][ones|s]=mod(coeff[j][ones|s]+(pop(s)%2?-1:1),q);if(!s)break}
   }
   let total=Array(M2+1).fill(0);
   for(let j=0;j<order.length;j++){let f1=0,f0=0;for(let x of order[j])if(x<0)f1|=1<<(-x-1);else f0|=1<<(x-1);
    for(let a=0;a<=M2;a++)if(coeff[j][a])for(let s=f0;;s=(s-1)&f0){ck(!(a&(s|f1)),"disjoint");total[a|s|f1]=mod(total[a|s|f1]+coeff[j][a]*(pop(s)%2?-1:1),q);if(!s)break}
   }
   ck(total.every((x,i)=>x===(i===0?1:0)),"full canonical identity");polynomialIdentities++;
   if(order[0][0]===u)ck(coeff.every((a,j)=>a.every((x,i)=>x===((j<2&&i===0)?1:0))),"order easy");
  }
  cases.push({n,variables:next,hidden:L,clauses:clauses.length,permutations:P.length,maxOccurrence:Math.max(...occ),models:counts.reduce((x,y)=>x+y,0)})
 }
 return {seed:254,cases,validity,accepted,uniqueChecks,fullAssignmentChecks,firstViolationChecks,coefficientChecks,polynomialIdentities,negative,maxOcc}
}
console.log(JSON.stringify(auditR254(),null,2));
