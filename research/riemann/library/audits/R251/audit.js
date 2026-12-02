// R251: exact finite audit, standard Node.js only.
function auditR251(){
 const check=(b,m)=>{if(!b)throw Error(m)};
 let seed=251;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 function field(q){
  if(q!==9)return {add:(a,b)=>(a+b)%q,mul:(a,b)=>(a*b)%q};
  // F3[u]/(u^2+1).
  return {add:(a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3),
    mul:(a,b)=>{let x=a%3,y=Math.floor(a/3),z=b%3,w=Math.floor(b/3);return (x*z+2*y*w)%3+3*((x*w+y*z)%3)}};
 }
 function digits(k,b,n){return Array.from({length:n},()=>{let x=k%b;k=Math.floor(k/b);return x})}
 function rows(q,d){
  const {add,mul}=field(q);return Array.from({length:q**(d+1)},(_,k)=>{
   const a=digits(k,q,d+1);
   return Array.from({length:q},(_,u)=>{let v=0;for(let i=d;i>=0;i--)v=add(mul(v,u),a[i]);return v});
  })
 }
 function dp(q,d){
  let cost=[0,0],split=[0,0];for(let s=2;s<=q;s++){
   let best=Infinity,jj=0;for(let j=1;j<s;j++)if(cost[j]+cost[s-j]<best){best=cost[j]+cost[s-j];jj=j}
   cost.push(q**Math.min(s,d+1)+best);split.push(jj)
  }return {cost,split}
 }
 function exhaustive(q,d,n){
  if(n===1)return [0];const a=[];for(let k=1;k<n;k++)for(let x of exhaustive(q,d,k))for(let y of exhaustive(q,d,n-k))a.push(x+y+q**Math.min(n,d+1));return a
 }
 let outputChecks=0,gateChecks=0,reuseChecks=0,shapeChecks=0,caseRows=[];
 for(const q of [3,5,7,9,11])for(let d=1;d<=Math.min(q-1,3);d++){
  if(q**(d+1)>10000)continue;
  const rr=rows(q,d),{cost,split}=dp(q,d),nodes=Array.from({length:q*q},(_,i)=>({v:1n<<BigInt(i),s:1,count:0})),cache=new Map();
  function emit(r,l,s){
   if(s===1)return l*q+r[l];
   const k=l+":"+r.slice(l,l+s).join(",");
   if(cache.has(k))return cache.get(k);
   const j=split[s],a=emit(r,l,j),b=emit(r,l+j,s-j);
   check((nodes[a].v&nodes[b].v)===0n,"cancellation");
   const id=nodes.length;nodes.push({v:nodes[a].v^nodes[b].v,s,a,b,count:0});cache.set(k,id);return id
  }
  for(const r of rr){
   const id=emit(r,0,q),expected=r.reduce((v,y,u)=>v|(1n<<BigInt(u*q+y)),0n);
   check(nodes[id].v===expected,"row");outputChecks++;
   let seen=new Set(),stack=[id];while(stack.length){let k=stack.pop();if(k<q*q)continue;check(!seen.has(k),"reconvergence");seen.add(k);const v=nodes[k];v.count++;stack.push(v.a,v.b)}
   check(seen.size===q-1,"tree size");
  }
  check(nodes.length-q*q===cost[q],"exact emitted count");
  for(const v of nodes.slice(q*q)){gateChecks++;check(v.count===q**Math.max(0,d+1-v.s),"reuse");reuseChecks++}
  if(q<=9){let all=exhaustive(q,d,q);shapeChecks+=all.length;check(Math.min(...all)===cost[q],"shape DP")}
  if(d===2)check(cost[q]===q**3*(Math.ceil(q/2)-1)+q*q*Math.floor(q/2),"quadratic formula");
  caseRows.push({q,d,outputs:rr.length,oldBound:rr.length*(Math.ceil(q/d)-1),exact:cost[q]});
 }
 // Symbolic F4 transform: a,b are independent F2-linear forms on all q^2 inputs.
 let fftOutputs=0,fftCases=[];
 for(const q of [3,9])for(let d=1;d<=3&&d<q;d++){
  const h=q===3?1:2,r=h*(d+1),N=q**(d+1),{add,mul}=field(q),rr=rows(q,d);
  let xor=0;
  const zero=[0n,0n],plus=(x,y)=>{xor+=2;return [x[0]^y[0],x[1]^y[1]]};
  function omega(x,k){if(k===0)return x;xor++;return k===1?[x[1],x[0]^x[1]]:[x[0]^x[1],x[0]]}
  function fft(v,k,sign){
   const a=v.slice();for(let j=0;j<k;j++){const st=3**j;for(let i=0;i<a.length;i+=3*st)for(let l=0;l<st;l++){
    const p=a[i+l],q=a[i+l+st],r=a[i+l+2*st];
    for(let b=0;b<3;b++)a[i+l+b*st]=plus(plus(p,omega(q,(3+sign*b)%3)),omega(r,(6+sign*2*b)%3))
   }}return a
  }
  const spec=Array.from({length:N},()=>zero);
  for(let u=0;u<q;u++){
   const v=fft(Array.from({length:q},(_,y)=>[1n<<BigInt(u*q+y),0n]),h,1);
   for(let m=0;m<q;m++){
    const mu=digits(m,3,h);let idx=0;
    for(let j=0;j<r;j++){
     let z=rr[3**j][u],dot=digits(z,3,h).reduce((s,x,k)=>s+x*mu[k],0)%3;idx+=dot*3**j;
    }
    spec[idx]=plus(spec[idx],v[m])
   }
  }
  const actual=fft(spec,r,-1);
  for(let i=0;i<N;i++){const expected=rr[i].reduce((v,y,u)=>v|(1n<<BigInt(u*q+y)),0n);check(actual[i][0]===expected&&actual[i][1]===0n,"Fourier symbolic");fftOutputs++}
  fftCases.push({q,d,outputs:N,rawBitXorUpper:xor})
 }
 // Deterministic injective linear hash by row-by-row conditional expectation.
 let hashCases=0,hashLabels=0,hashRows=0,hashGates=0,depthMax=0;
 function parity(x){let a=0;while(x){a^=1;x&=x-1n}return a}
 function hash(points,n){
  let diffs=[];for(let i=0;i<points.length;i++)for(let j=0;j<i;j++)diffs.push(points[i]^points[j]);
  const rows=[];while(diffs.length){
   let row=0n;
   function score(r,fixed){let a=0;for(let x of diffs)if((x>>BigInt(fixed))!==0n)a++;else if(!parity(x&r))a+=2;return a}
   for(let b=0;b<n;b++){const alt=row|(1n<<BigInt(b));if(score(alt,b+1)<score(row,b+1))row=alt}
   let left=diffs.filter(x=>!parity(x&row));check(left.length*2<=diffs.length,"conditional expectation");diffs=left;rows.push(row);
  }
  return rows
 }
 function runHash(n,points,labels){
  const rs=hash(points,n);hashRows+=rs.length;check(rs.length<=Math.min(n,Math.ceil(Math.log2(points.length*(points.length-1)/2+1))),"hash bound");
  const keys=points.map(x=>rs.reduce((a,r,j)=>a|(BigInt(parity(x&r))<<BigInt(j)),0n));
  check(new Set(keys).size===points.length,"injective");
  // Actual DAG: inputs, constants, XORs and binary AND/OR with NOT as XOR 1.
  let gates=[],depth=Array(n+2).fill(0);
  const c0=n,c1=n+1;
  function gate(op,a,b){let id=n+2+gates.length;gates.push([op,a,b]);depth.push(1+Math.max(depth[a],depth[b]));return id}
  function reduce(op,ids,def){if(!ids.length)return def;if(ids.length===1)return ids[0];const mid=ids.length>>1;return gate(op,reduce(op,ids.slice(0,mid),def),reduce(op,ids.slice(mid),def))}
  // Four Russians parity blocks, all required subsets built by balanced recursion.
  let B=rs.length,block=Math.max(1,Math.floor(Math.log2(Math.max(2,B)))),parts=Array.from({length:B},()=>[]);
  for(let l=0;l<n;l+=block){
   let z=Math.min(block,n-l),map=new Map([[0,c0]]);for(let i=0;i<z;i++)map.set(1<<i,l+i);
   function subset(m){if(map.has(m))return map.get(m);let ix=[];for(let i=0;i<z;i++)if(m&(1<<i))ix.push(i);let a=ix.slice(0,ix.length>>1).reduce((v,i)=>v|(1<<i),0);let r=gate("xor",subset(a),subset(m^a));map.set(m,r);return r}
   for(let j=0;j<B;j++){let mask=Number((rs[j]>>BigInt(l))&((1n<<BigInt(z))-1n));if(mask)parts[j].push(subset(mask))}
  }
  const hs=parts.map(p=>reduce("xor",p,c0)),not=new Map();
  function tree(ids,available){
   if(ids.length===1)return labels[ids[0]]?c1:c0;
   let b=available.find(j=>ids.some(i=>!(keys[i]&(1n<<BigInt(j))))&&ids.some(i=>keys[i]&(1n<<BigInt(j))));
   check(b!==undefined,"split");let l=ids.filter(i=>!(keys[i]&(1n<<BigInt(b)))),r=ids.filter(i=>keys[i]&(1n<<BigInt(b))),rest=available.filter(j=>j!==b);
   let a=tree(l,rest),c=tree(r,rest);if(!not.has(b))not.set(b,gate("xor",hs[b],c1));
   return gate("or",gate("and",not.get(b),a),gate("and",hs[b],c))
  }
  let out=tree(points.map((_,i)=>i),hs.map((_,i)=>i));
  for(let i=0;i<points.length;i++){
   const v=Array.from({length:n},(_,j)=>Number((points[i]>>BigInt(j))&1n));v.push(0,1);
   for(const [op,a,b] of gates)v.push(op==="xor"?v[a]^v[b]:op==="and"?v[a]&v[b]:v[a]|v[b]);
   check(v[out]===labels[i],"labels");hashLabels++
  }
  hashCases++;hashGates+=gates.length;depthMax=Math.max(depthMax,depth[out]);
 }
 for(let n=1;n<=4;n++){
  const lim=1<<n;for(let mask=1;mask<(1<<lim)&&n<=3;mask++){
   let points=Array.from({length:lim},(_,i)=>i).filter(i=>mask&(1<<i)).map(BigInt);runHash(n,points,points.map((_,i)=>i%2));
  }
  if(n===4)for(let t=1;t<=16;t++)runHash(n,Array.from({length:t},(_,i)=>BigInt(i)),Array.from({length:t},(_,i)=>i%2));
 }
 for(let t=0;t<120;t++){
  let n=8+(t%57),size=2+(t%45),s=new Set();while(s.size<size){let x=0n;for(let b=0;b<n;b+=16)x|=BigInt(rand(65536))<<BigInt(b);s.add(x&((1n<<BigInt(n))-1n))}
  runHash(n,[...s],Array.from({length:size},()=>rand(2)));
 }
 return {seed:251,caseRows,outputChecks,gateChecks,reuseChecks,shapeChecks,fftOutputs,fftCases,hashCases,hashLabels,hashRows,hashGates,depthMax}
}
console.log(JSON.stringify(auditR251(),null,2));
