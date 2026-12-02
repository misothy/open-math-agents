// R252 adversarial nonoptimal circuit audit.
function auditDeficit(){
 let seed=25202;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const ck=(b,m)=>{if(!b)throw Error(m)},pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 let cases=0,outputs=0,gates=0,optimal=0,suboptimal=0,duplicate=0,positiveLocal=0,positiveShare=0,maxExcess=0;
 for(let t=0;t<320;t++){
  const q=t%2?2:3,m=2+t%6,k=1+t%3,G=Array.from({length:k},()=>Array.from({length:m},()=>rnd(q))),N0=q**k,M=(1<<m)-1,W=new Map();
  for(let a=0;a<N0;a++){let v=[],z=a;for(let i=0;i<k;i++){v.push(z%q);z=Math.floor(z/q)}let w=Array.from({length:m},(_,j)=>v.reduce((s,x,i)=>(s+x*G[i][j])%q,0));W.set(w.join(","),w)}
  const words=[...W.values()],N=words.length,P=[],idx=[],weights=Array.from({length:M+1},()=>1+rnd(5));
  for(let S=1;S<=M;S++){idx[S]=Array.from({length:m},(_,i)=>i).filter(i=>S&(1<<i));P[S]=new Set(words.map(w=>idx[S].map(i=>w[i]).join(","))).size}
  let D=Array.from({length:m},()=>Array(M+1).fill(Infinity)),split=D.map(a=>a.map(()=>0));for(let h=0;h<m;h++)for(let S=1;S<=M;S++){if(pop(S)===1){D[h][S]=0;continue}if(!h)continue;for(let A=(S-1)&S;A;A=(A-1)&S){let B=S^A;if(!B)continue;let c=P[S]*weights[S]+D[h-1][A]+D[h-1][B];if(c<D[h][S]){D[h][S]=c;split[h][S]=A}}}
  const nodes=Array.from({length:m*q},(_,i)=>({v:1n<<BigInt(i),d:0,users:0})),cache=new Map(),mode=t%4;
  function emit(S,w,b){
   if(pop(S)===1)return idx[S][0]*q+w[idx[S][0]];
   const key=S+":"+idx[S].map(i=>w[i]).join(",");
   if(mode!==2&&cache.has(key)&&(mode!==3||rnd(3)!==0))return cache.get(key);
   let A;if(mode===0)A=split[b][S];else{let choices=[];for(let x=(S-1)&S;x;x=(x-1)&S)if(S^x)choices.push(x);A=choices[rnd(choices.length)]}
   const x=emit(A,w,b-1),y=emit(S^A,w,b-1);ck(!(nodes[x].v&nodes[y].v),"disjoint");
   const id=nodes.length;nodes.push({v:nodes[x].v^nodes[y].v,d:1+Math.max(nodes[x].d,nodes[y].d),x,y,S,users:0,key});cache.set(key,id);return id
  }
  let charge=[],H=0;
  for(let w of words){let id=emit(M,w,m-1),stack=[id],seen=new Set(),Q=0;H=Math.max(H,nodes[id].d);
   while(stack.length){let i=stack.pop();if(i<m*q)continue;ck(!seen.has(i),"repeat");seen.add(i);let g=nodes[i];g.users++;Q+=P[g.S]*weights[g.S];stack.push(g.x,g.y)}
   charge.push(Q);outputs++
  }
  const gg=nodes.slice(m*q).filter(g=>g.users>0),cost=gg.reduce((s,g)=>s+weights[g.S],0),d=D[H][M];
  ck(Number.isFinite(d),"DP feasible");let local=0,share=0;
  for(let Q of charge){ck(Q>=d,"local");local+=Q-d}
  for(let g of gg){ck(N>=P[g.S]*g.users,"capacity");share+=weights[g.S]*(N-P[g.S]*g.users);gates++}
  ck(N*(cost-d)===local+share,"deficit");
  const dup=new Set(gg.map(g=>g.key)).size<gg.length;
  if(cost===d){optimal++;ck(local===0&&share===0&&!dup,"optimal iff")}else{suboptimal++;ck(local+share>0,"nonopt")}
  if(dup)duplicate++;if(local>0)positiveLocal++;if(share>0)positiveShare++;maxExcess=Math.max(maxExcess,cost-d);cases++;
 }
 return {seed:25202,cases,outputs,gates,optimal,suboptimal,duplicate,positiveLocal,positiveShare,maxExcess};
}
console.log(JSON.stringify(auditDeficit(),null,2));
