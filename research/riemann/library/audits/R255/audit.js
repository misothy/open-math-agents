// R255 exact integer/rational rank-stopping audit.
function auditR255(){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b){let t=a%b;a=b;b=t}return a};
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),p2=x=>1n<<BigInt(x);
 const textQ=a=>a[0]+"/"+a[1];
 function rank(rows,width){const B=Array(width).fill(0);let r=0;for(let x of rows){for(let i=width-1;i>=0&&x;i--)if(x&(1<<i)){if(B[i])x^=B[i];else{B[i]=x;r++;break}}}return r}
 function parity(x){let z=0;while(x){z^=1;x&=x-1}return z}
 function stepCounts(T,c,H){
  const P=p2(T),C=p2(c),B=2n*P*C;
  let valid=Array(T+1).fill(0n);valid[0]=1n;let bad=0n,hits=[],fixed=[],alive=[],prefixAdaptive=Q(0);
  for(let j=1;j<=H;j++){
   let next=Array(T+1).fill(0n),h=0n;
   for(let r=0;r<=T;r++){const z=p2(r);h+=valid[r]*z*(C-1n);next[r]+=valid[r]*z;if(r<T)next[r+1]+=valid[r]*(P-z)*C}
   bad=bad*P*C+h;valid=next;hits.push(h);
   let den=B**BigInt(j),v=valid.reduce((s,x)=>s+x,0n);
   fixed.push(Q(bad,den));alive.push(v+bad);prefixAdaptive=add(prefixAdaptive,Q(h,den));
   ck(v+bad===(P*C)**BigInt(j),"survival count");
   ck(le(fixed[j-1],Q(1,p2(T))),"fixed union bound");
  }
  return {hits,fixed,alive,adaptive:prefixAdaptive}
 }
 function unbounded(T,c){
  const P=p2(T),C=p2(c),v=Array(T+1);v[T]=Q(C-1n,2n*C-1n);
  for(let r=T-1;r>=0;r--){const z=p2(r);v[r]=div(add(mul(Q((P-z)*C),v[r+1]),Q(z*(C-1n))),Q(2n*P*C-z))}
  for(let r=0;r<=T;r++){
   const z=p2(r),a=Q((P-z)*C,2n*P*C),b=Q(z,2n*P*C),d=Q(z*(C-1n),2n*P*C);
   ck(eq(v[r],add(add(mul(a,v[Math.min(T,r+1)]),mul(b,v[r])),d)),"Bellman fixed point");
   ck(le(Q(0),v[r])&&le(v[r],Q(1,2)),"range");
  }
  return v[0]
 }
 let matrices=0,rhsChecks=0,exhaustiveCases=0,firstHits=0,projectionChecks=0;
 for(let T=0;T<=3;T++)for(let c=1;c<=3;c++){
  const H=3,P=1<<T,C=1<<c,limit=P*C,full=[],pad=[],first=Array(H).fill(0n),bad=Array(H).fill(0n);
  function visit(j,wasBad){
   if(j===H)return;
   for(let row=0;row<limit;row++){
    const rhs=parity(row); // actual all-ones witness
    for(let b=0;b<=1;b++){ck((b===rhs)===((parity(row)^b)===0),"rhs");rhsChecks++}
    full.push(row);pad.push(row&(P-1));const now=rank(full,T+c)>rank(pad,T);
    if(wasBad)ck(now,"obstruction monotone");
    if(now){bad[j]++;if(!wasBad){first[j]++;firstHits++}}
    // Independently enumerate padding assignments to test every core target
    // (selector column plus each original-core column).
    if(j<=1||limit<=8){
     let feasible=true;
     for(let i=0;i<c;i++){
      let found=false;for(let x=0;x<P;x++)if(full.every((v,k)=>parity(x&pad[k])===((v>>(T+i))&1))){found=true;break}
      if(!found){feasible=false;break}
     }
     ck(feasible===!now,"actual column-span projection");projectionChecks++;
    }
    matrices++;visit(j+1,now);full.pop();pad.pop()
   }
  }
  visit(0,false);
  const x=stepCounts(T,c,H),B=BigInt(2*limit);
  for(let j=0;j<H;j++){ck(first[j]===x.hits[j],"actual first hit");ck(eq(Q(bad[j],B**BigInt(j+1)),x.fixed[j]),"actual fixed obstruction")}
  exhaustiveCases++
 }
 let bellmanCases=0,horizonChecks=0,adaptiveImprovement=0,examples=[],maxRatio=Q(0);
 for(let T=0;T<=40;T++)for(let c=1;c<=8;c++){
  const H=T+12,u=unbounded(T,c),x=stepCounts(T,c,H),f=Q(p2(c)-1n,p2(c)),low=mul(f,Q(Math.max(T-1,0),p2(T+1))),high=mul(f,Q(T+2,p2(T+1)));
  ck(le(low,u)&&le(u,high),"sharp order bounds");
  ck(le(x.adaptive,u)&&le(sub(u,x.adaptive),Q(1,p2(H))),"finite horizon error");
  let maxfixed=x.fixed.reduce((a,b)=>le(a,b)?b:a,Q(0));
  ck(le(maxfixed,u),"adaptive dominates fixed");
  if(maxfixed[0]>0n){const ratio=div(u,maxfixed);if(le(maxRatio,ratio))maxRatio=ratio}
  if(!le(u,Q(1,p2(T))))adaptiveImprovement++;
  if([4,8,16,32].includes(T)&&[1,4,8].includes(c))examples.push({T,c,adaptive:textQ(u),scaledAdaptive:Number(u[0])/Number(u[1])*2**T,fixedMaxScaled:Number(maxfixed[0])/Number(maxfixed[1])*2**T});
  bellmanCases++;horizonChecks+=H
 }
 return {exhaustiveCases,matrices,rhsChecks,firstHits,projectionChecks,bellmanCases,horizonChecks,adaptiveImprovement,maxRatio:textQ(maxRatio),examples};
}
console.log(JSON.stringify(auditR255(),null,2));
