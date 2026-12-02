// R256 independent occurrence-two weighted transfer matrix audit.
function auditOcc2(){
 let seed=2562;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},ck=(b,m)=>{if(!b)throw Error(m)};
 let formulas=0,coeffChecks=0,assignmentChecks=0,paths=0,cycles=0,parallel=0,isolated=0,contradictions=0;
 function mod(x,q){return ((x%q)+q)%q}
 function coefDP(F,j,x,q){
  const n=x.length,fix=new Map(F[j].map(l=>[Math.abs(l)-1,l<0?1:0])),W=x.map((a,i)=>fix.has(i)?[0,0]:[mod(1-a,q),mod(a,q)]),E=[],adj=Array.from({length:n},()=>[]);
  for(let i=0;i<j;i++){let c=[],sat=false;for(let l of F[i]){let k=Math.abs(l)-1;if(fix.has(k)){if(fix.get(k)===(l>0?1:0)){sat=true;break}}else c.push(l)}if(sat)continue;if(!c.length){contradictions++;return 0}
   if(c.length===1){let l=c[0],k=Math.abs(l)-1;W[k][l>0?0:1]=0}
   else{let [a,b]=c,i=Math.abs(a)-1,k=Math.abs(b)-1,e=E.length;E.push({i,k,ai:a>0?1:0,ak:b>0?1:0});adj[i].push(e);adj[k].push(e)}
  }
  ck(adj.every(a=>a.length<=2),"degree");
  const other=(e,v)=>E[e].i===v?E[e].k:E[e].i;
  const factor=(e,v,a,b)=>{let t=E[e];return v===t.i?Number(a===t.ai||b===t.ak):Number(a===t.ak||b===t.ai)};
  let seen=new Set(),ans=1;
  for(let i=0;i<n;i++)if(!fix.has(i)&&!seen.has(i)){
   let comp=[],stack=[i];seen.add(i);while(stack.length){let v=stack.pop();comp.push(v);for(let e of adj[v]){let w=other(e,v);if(!seen.has(w)){seen.add(w);stack.push(w)}}}
   if(comp.length===1){isolated++;ans=mod(ans*(W[i][0]+W[i][1]),q);continue}
   let start=comp.find(v=>adj[v].length===1),cyc=start===undefined;if(cyc){start=i;cycles++;if(comp.length===2)parallel++}else paths++;
   let order=[start],eds=[],v=start,prev=-1;while(true){let e=adj[v].find(e=>e!==prev);if(e===undefined)break;let w=other(e,v);eds.push(e);if(w===start)break;order.push(w);prev=e;v=w}
   ck(order.length===comp.length&&eds.length===order.length-(cyc?0:1),"component order");
   let val=0;
   for(let b=0;b<=1;b++){let d=[0,0];d[b]=W[start][b];for(let k=1;k<order.length;k++){let next=[0,0];for(let a=0;a<2;a++)for(let c=0;c<2;c++)next[c]=mod(next[c]+d[a]*factor(eds[k-1],order[k-1],a,c)*W[order[k]][c],q);d=next}
    for(let a=0;a<2;a++)val=mod(val+d[a]*(cyc?factor(eds[eds.length-1],order[order.length-1],a,b):1),q);
   }
   ans=mod(ans*val,q);
  }
  return ans
 }
 function brute(F,j,x,q){
  let n=x.length,J=new Set(F[j].map(l=>Math.abs(l)-1)),s=0;
  for(let mask=0;mask<(1<<n);mask++){
   let ok=F[j].every(l=>((mask>>(Math.abs(l)-1))&1)!==(l>0?1:0))&&F.slice(0,j).every(c=>c.some(l=>((mask>>(Math.abs(l)-1))&1)===(l>0?1:0)));assignmentChecks++;
   if(ok){let w=1;for(let i=0;i<n;i++)if(!J.has(i))w=mod(w*(((mask>>i)&1)?x[i]:1-x[i]),q);s=mod(s+w,q)}
  }
  return s
 }
 function run(F,n){
  let occ=Array(n).fill(0);for(let c of F){ck(c.length<=2&&new Set(c.map(Math.abs)).size===c.length,"syntax");for(let l of c)occ[Math.abs(l)-1]++}ck(occ.every(x=>x<=2),"occ");
  for(let q of [2,3,5,6,7]){let x=Array.from({length:n},()=>rand(q));for(let j=0;j<F.length;j++){let a=coefDP(F,j,x,q),b=brute(F,j,x,q);ck(a===b,"transfer comparison");coeffChecks++}}formulas++;
 }
 // Include explicit cycles before the designated unit and path cases.
 for(let m=2;m<=9;m++){let F=[];for(let i=0;i<m;i++)F.push([-(i+1),(i+1)%m+1]);F.push([m+1],[-(m+1)]);run(F,m+1)}
 for(let t=0;t<400;t++){let n=2+t%8,slots=Array.from({length:n-1},(_,i)=>[i+1,i+1]).flat(),F=[];while(slots.length){let i=rand(slots.length),a=slots.splice(i,1)[0],c=[rand(2)?a:-a];if(slots.length&&rand(3)){let ix=slots.map((b,j)=>b!==a?j:-1).filter(j=>j>=0);if(ix.length){let b=slots.splice(ix[rand(ix.length)],1)[0];c.push(rand(2)?b:-b)}}F.push(c)}F.splice(rand(F.length+1),0,[n]);F.push([-n]);run(F,n)}
 return {initialSeed:2562,formulas,coeffChecks,assignmentChecks,paths,cycles,parallel,isolated,contradictions}
}
console.log(JSON.stringify(auditOcc2(),null,2));
