// R252 exact independent audit.
function auditR252(){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 let seed=252;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 let cases=0,feasible=0,infeasible=0,wordChecks=0,gates=0,saturation=0,treeChecks=0,strict=0,arrivalCases=0,nonregular=0,gap=0,adaptive=0,firstGap=null,firstAdaptive=null;
 const examples=[];
 function run(q,k,m,G,arrival,weight){
  const words=new Map();for(let x=0;x<q**k;x++){let a=[],z=x;for(let i=0;i<k;i++){a.push(z%q);z=Math.floor(z/q)}let w=Array.from({length:m},(_,j)=>a.reduce((s,v,i)=>(s+v*G[i][j])%q,0));words.set(w.join(","),w)}
  const W=[...words.values()],N=W.length,M=(1<<m)-1,maxH=Math.max(...arrival)+m-1;
  let idx=[],P=[],f=[];
  for(let S=1;S<=M;S++){idx[S]=Array.from({length:m},(_,i)=>i).filter(i=>S&(1<<i));const count=new Map();for(let w of W){const key=idx[S].map(i=>w[i]).join(",");count.set(key,(count.get(key)||0)+1)}P[S]=count.size;f[S]=count;ck([...count.values()].every(x=>x*P[S]===N),"fiber")}
  let C=Array.from({length:maxH+1},()=>Array(M+1).fill(Infinity)),split=C.map(a=>a.map(()=>0));
  for(let h=0;h<=maxH;h++)for(let S=1;S<=M;S++){
   if(pop(S)===1){if(arrival[idx[S][0]]<=h)C[h][S]=0;continue}if(!h)continue;
   for(let A=(S-1)&S;A;A=(A-1)&S){const B=S^A;if(!B)continue;const c=C[h-1][A]+C[h-1][B]+P[S]*weight[S];if(c<C[h][S]){C[h][S]=c;split[h][S]=A}}
  }
  function shapes(S){if(pop(S)===1)return [{depth:arrival[idx[S][0]],cost:0}];let a=[];for(let A=(S-1)&S;A;A=(A-1)&S){let B=S^A;if(!B||!(A&(S&-S)))continue;for(let x of shapes(A))for(let y of shapes(B))a.push({depth:1+Math.max(x.depth,y.depth),cost:x.cost+y.cost+P[S]*weight[S]})}return a}
  const all=m<=5?shapes(M):null;if(all)treeChecks+=all.length;
  let cs=[];cases++;if(arrival.some(x=>x!==0))arrivalCases++;
  for(let h=0;h<=maxH;h++){
   const v=C[h][M];if(all)ck(v===all.reduce((a,x)=>x.depth<=h?Math.min(a,x.cost):a,Infinity),"enumeration");
   if(h)ck(v<=C[h-1][M],"monotone");
   if(!Number.isFinite(v)){infeasible++;continue}feasible++;cs.push(v);
   let nodes=Array.from({length:m*q},(_,i)=>({v:1n<<BigInt(i),d:arrival[Math.floor(i/q)],use:0})),cache=new Map();
   function emit(S,w,b){if(pop(S)===1)return idx[S][0]*q+w[idx[S][0]];let key=S+":"+idx[S].map(i=>w[i]).join(",");if(cache.has(key))return cache.get(key);
    let A=split[b][S];ck(A!==0,"split");let a=emit(A,w,b-1),c=emit(S^A,w,b-1);ck(!(nodes[a].v&nodes[c].v),"disjoint");
    let id=nodes.length;nodes.push({v:nodes[a].v^nodes[c].v,d:1+Math.max(nodes[a].d,nodes[c].d),a,c,S,use:0});cache.set(key,id);return id
   }
   for(let w of W){let id=emit(M,w,h);let exp=w.reduce((x,a,i)=>x|(1n<<BigInt(i*q+a)),0n);ck(nodes[id].v===exp&&nodes[id].d<=h,"output");wordChecks++;
    let st=[id],seen=new Set();while(st.length){let i=st.pop();if(i<m*q)continue;ck(!seen.has(i),"tree");seen.add(i);nodes[i].use++;st.push(nodes[i].a,nodes[i].c)}ck(seen.size===m-1,"tree size");
   }
   ck(nodes.slice(m*q).reduce((s,x)=>s+weight[x.S],0)===v,"exact cost");
   for(let g of nodes.slice(m*q)){gates++;ck(g.use*P[g.S]===N,"saturation");saturation++}
  }
  if(cs[0]>cs[cs.length-1]){strict++;if(examples.length<6)examples.push({q,k,m,G,arrival,weight,first:cs[0],last:cs[cs.length-1],frontier:C.map(x=>Number.isFinite(x[M])?x[M]:null)})}
 }
 for(let m=1;m<=4;m++)for(let z=0;z<2**(2*m);z++){let G=Array.from({length:2},(_,i)=>Array.from({length:m},(_,j)=>(z>>(i*m+j))&1));run(2,2,m,G,Array(m).fill(0),Array(1<<m).fill(1))}
 for(let t=0;t<120;t++){let q=t%2?2:3,k=1+t%3,m=2+t%6,G=Array.from({length:k},()=>Array.from({length:m},()=>rnd(q)));run(q,k,m,G,Array.from({length:m},()=>rnd(4)),Array.from({length:1<<m},()=>1+rnd(5)))}
 // Nonregular 3-coordinate words: exact union-of-pairs optimum, independently enumerate
 // the candidate pair subset masks, and compare to row-by-row fractional lower bound.
 const words=Array.from({length:8},(_,x)=>[x&1,(x>>1)&1,(x>>2)&1]);
 for(let mask=1;mask<256;mask++){
  let W=words.filter((_,i)=>mask&(1<<i)),N=W.length,pairs=[[0,1],[0,2],[1,2]],keys=[],choices=W.map(w=>pairs.map(([a,b],i)=>{let key=i+":"+w[a]+w[b];if(!keys.includes(key))keys.push(key);return keys.indexOf(key)}));
  const freq=keys.map((_,i)=>choices.filter(a=>a.includes(i)).length);
  let min=Infinity;for(let s=0;s<(1<<keys.length);s++){if(pop(s)>=min)continue;if(choices.every(a=>a.some(x=>s&(1<<x))))min=pop(s)}
  let unionBest=Infinity;function visit(i,s){if(i===N){unionBest=Math.min(unionBest,pop(s));return}for(let a of choices[i])visit(i+1,s|(1<<a))}visit(0,0);ck(min===unionBest,"pair cover");
  const shared=Math.min(...pairs.map((_,i)=>new Set(choices.map(a=>a[i])).size));const lcm=840;const lower=choices.reduce((s,a)=>s+Math.min(...a.map(x=>lcm/freq[x])),0);
  ck(lower<=min*lcm,"fractional lower");nonregular++;
  if(min<shared){adaptive++;if(!firstAdaptive)firstAdaptive={words:W,exact:N+min,common:N+shared,lower:N+lower/lcm}}
  if(lower<min*lcm){gap++;if(!firstGap)firstGap={words:W,exact:N+min,common:N+shared,lower:N+lower/lcm}}
 }
 return {seed:252,cases,arrivalCases,feasible,infeasible,wordChecks,gates,saturation,treeChecks,strict,examples,nonregular,adaptive,gap,firstGap,firstAdaptive}
}
console.log(JSON.stringify(auditR252(),null,2));
