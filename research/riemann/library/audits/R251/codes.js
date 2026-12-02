// R251: exact subset-DP audit for linear-code incidence matrices.
function auditCodes(){
 let seed=25101,cases=0,rows=0,gates=0,usage=0,treeChecks=0,zeroCols=0,repeatedCols=0;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n},check=(b,m)=>{if(!b)throw Error(m)};
 function run(q,k,m,G){
  cases++;const words=new Map();for(let x=0;x<q**k;x++){let a=[],z=x;for(let i=0;i<k;i++){a.push(z%q);z=Math.floor(z/q)}let w=Array.from({length:m},(_,j)=>a.reduce((s,v,i)=>(s+v*G[i][j])%q,0));words.set(w.join(","),w)}
  const W=[...words.values()],N=W.length,full=(1<<m)-1;
  let rankCount=[],C=[],split=[],idx=[];
  for(let S=1;S<=full;S++){let I=Array.from({length:m},(_,i)=>i).filter(i=>S&(1<<i));idx[S]=I;
   const counts=new Map();for(let w of W){let z=I.map(i=>w[i]).join(",");counts.set(z,(counts.get(z)||0)+1)}
   rankCount[S]=counts.size;check([...counts.values()].every(x=>x*counts.size===N),"uniform projection");
   if(I.length===1){C[S]=0;if(counts.size===1)zeroCols++;continue}
   C[S]=Infinity;for(let A=(S-1)&S;A;A=(A-1)&S){let B=S^A;if(B&&C[A]+C[B]+counts.size<C[S]){C[S]=C[A]+C[B]+counts.size;split[S]=A}}
  }
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(G.every(r=>r[i]===r[j]))repeatedCols++;
  let nodes=Array.from({length:q*m},(_,i)=>({v:1n<<BigInt(i),count:0})),cache=new Map();
  function emit(S,w){let I=idx[S];if(I.length===1)return I[0]*q+w[I[0]];
   let key=S+":"+I.map(i=>w[i]).join(",");if(cache.has(key))return cache.get(key);
   let a=emit(split[S],w),b=emit(S^split[S],w);check((nodes[a].v&nodes[b].v)===0n,"disjoint");let id=nodes.length;nodes.push({v:nodes[a].v^nodes[b].v,a,b,S,count:0});cache.set(key,id);return id
  }
  for(let w of W){let id=emit(full,w),v=w.reduce((x,y,i)=>x|(1n<<BigInt(i*q+y)),0n);check(nodes[id].v===v,"word output");rows++;let stack=[id],seen=new Set();while(stack.length){let j=stack.pop();if(j<q*m)continue;check(!seen.has(j),"tree");seen.add(j);nodes[j].count++;stack.push(nodes[j].a,nodes[j].b)}check(seen.size===m-1,"tree size")}
  check(nodes.length-q*m===C[full],"optimum");
  for(let v of nodes.slice(q*m)){gates++;check(v.count*rankCount[v.S]===N,"usage");usage++}
  if(m<=5){
   function enumerate(S){if(idx[S].length===1)return [0];let out=[];for(let A=(S-1)&S;A;A=(A-1)&S){let B=S^A;if(!B||!(A&(S&-S)))continue;for(let a of enumerate(A))for(let b of enumerate(B))out.push(rankCount[S]+a+b)}return out}
   let arr=enumerate(full);treeChecks+=arr.length;check(Math.min(...arr)===C[full],"subset exhaustive");
  }
 }
 for(let m=1;m<=4;m++)for(let x=0;x<2**(2*m);x++){let G=Array.from({length:2},(_,i)=>Array.from({length:m},(_,j)=>(x>>(i*m+j))&1));run(2,2,m,G)}
 for(let t=0;t<120;t++){let q=t%2?2:3,k=1+t%4,m=1+t%7,G=Array.from({length:k},()=>Array.from({length:m},()=>rand(q)));run(q,k,m,G)}
 return {seed:25101,cases,rows,gates,usage,treeChecks,zeroCols,repeatedCols}
}
console.log(JSON.stringify(auditCodes(),null,2));
