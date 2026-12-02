// R252 exact independent binary three-coordinate matching audit.
function auditMatching(){
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 let cases=0,strictCeil=0,firstStrict=null,matchChecks=0,adaptive=0;
 for(let mask=1;mask<256;mask++){
  const W=Array.from({length:8},(_,x)=>x).filter(x=>mask&(1<<x)),N=W.length;
  const sets=new Set();
  for(let w of W)for(let bit=1;bit<8;bit*=2){let i=W.indexOf(w^bit),S=1<<W.indexOf(w);if(i>=0)S|=1<<i;sets.add(S)}
  const all=[...sets],M=(1<<N)-1;
  let best=Array(M+1).fill(Infinity);best[0]=0;
  for(let s=0;s<M;s++)if(Number.isFinite(best[s]))for(let a of all)best[s|a]=Math.min(best[s|a],best[s]+1);
  // Matching recurrence over unmatched word subsets.
  const dp=Array(M+1).fill(0);
  for(let s=1;s<=M;s++){let bit=s&-s,i=31-Math.clz32(bit),rest=s^bit;dp[s]=dp[rest];for(let j=0;j<N;j++)if(rest&(1<<j)){let d=W[i]^W[j];if(pop(d)===1)dp[s]=Math.max(dp[s],1+dp[rest^(1<<j)])}}
  if(N-dp[M]!==best[M])throw Error("matching equivalence");
  let isolated=W.filter(w=>!W.some(v=>pop(v^w)===1)).length,twiceLower=3*N+isolated;
  if(2*(N+best[M])<twiceLower)throw Error("lower");
  if(N+best[M]>Math.ceil(twiceLower/2)){strictCeil++;if(!firstStrict)firstStrict={words:W.map(x=>[x&1,(x>>1)&1,(x>>2)&1]),exact:N+best[M],lower:twiceLower/2,matching:dp[M]}}
  let common=Math.min(...[1,2,4].map(b=>new Set(W.map(w=>w&~b)).size));
  if(best[M]<common)adaptive++;
  matchChecks+=M;cases++;
 }
 return {cases,matchChecks,strictCeil,firstStrict,adaptive};
}
console.log(JSON.stringify(auditMatching(),null,2));
