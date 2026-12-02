"use strict";
function audit(){
const counts={colorings:0,fixed_extrema:0,global_extrema:0,unions:0,virtual_pairs:0,actual_masks:0,corruption_checks:0,profile_checks:0,ensemble_checks:0};
function check(x,s){if(!x)throw Error(s)}
const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
const formula=(n,b,t)=>Math.max(t*(n-t),Math.ceil((b-t*t)/2));
for(let n=2;n<=4;n++){
 const N=n*n, T=Math.floor(n/2), B=Math.floor(N/2), all=(1<<N)-1, mins=Array.from({length:T+1},()=>Array(B+1).fill(Infinity));
 for(let x=0;x<=all;x++){
  counts.colorings++;let d=0,m=0;for(let i=0;i<n;i++)d+=(x>>(i*n+i))&1;
  let t=Math.min(d,n-d),b=Math.min(pop(x),N-pop(x));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let v=((x>>(i*n+i))&1)+((x>>(j*n+j))&1)+((x>>(i*n+j))&1)+((x>>(j*n+i))&1);m+=+(v!==0&&v!==4)}
  for(let s=0;s<=b;s++)mins[t][s]=Math.min(mins[t][s],m)
 }
 for(let b=0;b<=B;b++){
  for(let t=0;t<=T;t++){check(mins[t][b]===formula(n,b,t),"fixed extremum "+[n,b,t,mins[t][b]]);counts.fixed_extrema++}
  let x=n-Math.sqrt(n*n-b), cand=[Math.floor(x),Math.ceil(x)].map(t=>Math.max(0,Math.min(T,t)));
  check(Math.min(...mins.map(row=>row[b]))===Math.min(...cand.map(t=>formula(n,b,t))),"global extremum");counts.global_extrema++
 }
}
let seed=270272;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p]))}
function matches(a,k){if(!k)return [[]];let out=[];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let tail of matches(a.filter((_,z)=>z!==i&&z!==j),k-1))out.push([[a[i],a[j]],...tail]);return out}
function bitmat(p,n){return p.reduce((x,j,i)=>x|(1<<(i*n+j)),0)}
let summaries=[];
for(let n=2;n<=4;n++){
 const ps=perms(Array.from({length:n},(_,i)=>i)), mats=ps.map(p=>bitmat(p,n)), valid=new Set(mats),all=(1<<(n*n))-1;
 for(let k=1;k<=Math.floor(n/2);k++){
  let ms=matches(Array.from({length:n},(_,i)=>i),k);
  for(let trial=0;trial<20;trial++){
   let r=1+rng(5),rs=[];for(let j=0;j<r;j++){let c;do{c=rng(all+1)}while(Math.min(pop(c),n*n-pop(c))<Math.ceil(n*n/3));let A=new Set(),B=new Set();for(let x of mats){if(rng(3))A.add(x&c);if(rng(3))B.add(x&(all^c));}rs.push({c,A,B})}
   const label=x=>rs.findIndex(z=>z.A.has(x&z.c)&&z.B.has(x&(all^z.c)));
   const labels=mats.map(label), sizes=Array(r).fill(0);for(let l of labels)if(l>=0)sizes[l]++;
   let joint=Array(r).fill(0), bad=Array(r).fill(0), col=Array(r).fill(0), actual=0;
   let virtualDen=ps.length*ms.length*2**k, actualDen=ps.length*ms.length*17**k;
   for(let i=0;i<ps.length;i++)for(let M of ms){
    let p=ps[i],P=mats[i],l=labels[i],blocks=M.map(([a,b])=>[a*n+p[a],a*n+p[b],b*n+p[a],b*n+p[b]]),blockMasks=blocks.map(b=>b.reduce((x,z)=>x|(1<<z),0));
    for(let v=0;v<2**k;v++){
     let q=p.slice();for(let j=0;j<k;j++)if(v>>j&1){let [a,b]=M[j];[q[a],q[b]]=[q[b],q[a]]}
     let Q=bitmat(q,n);counts.virtual_pairs++;
     if(l<0)continue;let c=rs[l].c,H=(P&c)|(Q&(all^c));if(valid.has(H))col[l]++;
     if(label(Q)===l){joint[l]++;if(!valid.has(H)){bad[l]++;check(label(H)>=0,"hybrid membership")}}
    }
    for(let v=0;v<17**k;v++){
     let H=P,z=v;for(let j=0;j<k;j++){let d=z%17;z=Math.floor(z/17);if(d){H&=~blockMasks[j];for(let b=0;b<4;b++)if((d-1)>>b&1)H|=1<<blocks[j][b]}}
     counts.actual_masks++;if(!valid.has(H)&&label(H)>=0)actual++;
    }
   }
   for(let j=0;j<r;j++)check(joint[j]*ps.length**2>=sizes[j]**2*virtualDen,"orbit Jensen");
   check(actual>=bad.reduce((a,b)=>a+b,0),"tilted corruption injection");
   // Exact per-label collision average (not residual asymptotic bound, since small n).
   let profile=0;for(let j=0;j<r;j++)profile+=Math.max(0,sizes[j]**2*virtualDen-col[j]*ps.length**2);
   check(actual*ps.length**2>=profile,"positive-part profile");
   counts.corruption_checks++;counts.profile_checks++;counts.unions++;
   summaries.push({p:ps.length,r,s:sizes.reduce((a,b)=>a+b,0),q:sizes.reduce((a,b)=>a+b*b,0)});
  }
 }
}
for(let i=0;i<1000;i++){
 let x=Array.from({length:1+rng(7)},()=>summaries[rng(summaries.length)]), a=x.reduce((s,z)=>s+z.s/z.p,0), b=x.reduce((s,z)=>s+z.q/(z.p*z.p),0), r=x.reduce((s,z)=>s+z.r,0);
 check(b*r+1e-10>=a*a,"expected budget");counts.ensemble_checks++;
}
return counts
}
console.log(JSON.stringify(audit(),null,2));
