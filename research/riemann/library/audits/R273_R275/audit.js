"use strict";
function audit(){
const counts={cuts:0,permutations:0,expectation_checks:0,martingale_checks:0,tail_checks:0,nonvacuous_tail_checks:0,matching_collision_checks:0,row_stripe_checks:0,signature_checks:0,unions:0,virtual_pairs:0,actual_tokens:0,margin_witnesses:0,profile_checks:0,normalization_checks:0,degenerate_controls:0};
const ck=(b,s)=>{if(!b)throw Error(s)};
let seed=273275;const rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;seed>>>=0;return seed%n};
const pop=x=>{let s=0;while(x){x&=x-1;s++}return s};
const ch=n=>n*(n-1)/2;
function perm(a){return a.length?a.flatMap((v,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[v,...p])):[[]]}
function match(a,k){if(!k)return [[]];let o=[];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let q of match(a.filter((_,l)=>l!==i&&l!==j),k-1))o.push([[a[i],a[j]],...q]);return o}
function W(n,z,k){if(z<0||z>n||k<0||2*k>n)return 0;if(!k)return 1;return 2*ch(z)*W(n-2,z-2,k-1)+2*ch(n-z)*W(n-2,z,k-1)+z*(n-z)*W(n-2,z-1,k-1)}
function bm(p,n){return p.reduce((x,v,i)=>x|(1<<(i*n+v)),0)}
function bit(c,n,i,j){return (c>>>(i*n+j))&1}
function sig(c,n,p){let r=0,s=0;for(let i=0;i<n;i++)if(bit(c,n,i,p[i])){r|=1<<i;s|=1<<p[i]}return r+(s<<n)}
for(let n=2;n<=8;n++){
 const a=Array.from({length:n},(_,i)=>i);
 for(let k=0;k<=Math.floor(n/2);k++){
  let ms=match(a,k);
  for(let z=0;z<=n;z++){
   let tot=ms.reduce((s,M)=>s+2**(k-M.filter(([i,j])=>(i<z)!==(j<z)).length),0);
   ck(tot===W(n,z,k),"stripe "+[n,z,k,tot,W(n,z,k)]);counts.row_stripe_checks++;
  }
 }
}
for(let n=2;n<=4;n++){
 let a=Array.from({length:n},(_,i)=>i),ps=perm(a), all=(1<<(n*n))-1, cs=n<=3?Array.from({length:all+1},(_,i)=>i):Array.from({length:500},()=>rng(all+1));
 for(let c of cs){
  counts.cuts++;let zlist=ps.map(p=>p.reduce((s,j,i)=>s+bit(c,n,i,j),0));counts.permutations+=ps.length;
  ck(zlist.reduce((s,x)=>s+x,0)*n===pop(c)*ps.length,"mean");counts.expectation_checks++;
  let levels=Array.from({length:n},()=>new Map());
  ps.forEach((p,i)=>{for(let j=0;j<n;j++){let pre=p.slice(0,j).join(","),next=p[j],v=levels[j].get(pre)||new Map(),q=v.get(next)||[0,0];q[0]+=zlist[i];q[1]++;v.set(next,q);levels[j].set(pre,v)}});
  for(let level of levels)for(let v of level.values()){let means=[...v.values()].map(([s,m])=>s/m);ck(Math.max(...means)-Math.min(...means)<=2+1e-12,"martingale range");counts.martingale_checks++}
  for(let q=1;q<=n;q++){let bound=2*Math.exp(-q*q/(2*n)),actual=zlist.filter(z=>Math.abs(z-pop(c)/n)>=q-1e-12).length/ps.length;ck(actual<=bound+1e-12,"tail");counts.tail_checks++;if(bound<1)counts.nonvacuous_tail_checks++}
  for(let k=1;k<=Math.floor(n/2);k++){let ms=match(a,k);for(let pi=0;pi<ps.length;pi++){let p=ps[pi],z=zlist[pi],s=0;
   for(let M of ms){let mixed=M.filter(([i,j])=>{let x=bit(c,n,i,p[i])+bit(c,n,i,p[j])+bit(c,n,j,p[i])+bit(c,n,j,p[j]);return x!==0&&x!==4}).length;s+=2**(k-mixed);
    if(n<=3||pi===0&&c===cs[0])for(let v=0;v<2**k;v++){let q=p.slice(),change=false;M.forEach(([i,j],b)=>{if(v>>b&1){let x=bit(c,n,i,p[i])+bit(c,n,i,p[j])+bit(c,n,j,p[i])+bit(c,n,j,p[j]);change||=x!==0&&x!==4;[q[i],q[j]]=[q[j],q[i]]}});ck((sig(c,n,p)===sig(c,n,q))===!change,"signature");counts.signature_checks++}
   }
   ck(s<=W(n,z,k),"collision bound");counts.matching_collision_checks++;
  }}
 }
}
for(let n of [6,7,8]){
 let ps=perm(Array.from({length:n},(_,i)=>i));
 for(let trial=0;trial<5;trial++){
  let c=Array.from({length:n*n},()=>rng(2)),z=ps.map(p=>p.reduce((s,j,i)=>s+c[i*n+j],0)),mean=c.reduce((a,b)=>a+b,0)/n;
  ck(Math.abs(z.reduce((a,b)=>a+b,0)/ps.length-mean)<1e-10,"large mean");counts.expectation_checks++;counts.permutations+=ps.length;
  for(let q=1;q<=n;q++){let bound=2*Math.exp(-q*q/(2*n));ck(z.filter(v=>Math.abs(v-mean)>=q-1e-12).length/ps.length<=bound+1e-12,"large tail");counts.tail_checks++;if(bound<1)counts.nonvacuous_tail_checks++}
 }
}
function statMasks(n,gr,gc){let full=(1<<(n*n))-1, masks=[full];for(let i=0;i<gr-1;i++){let x=0;for(let r=0;r<n;r++)if(r%gr===i)for(let j=0;j<n;j++)x|=1<<(r*n+j);masks.push(x)}for(let i=0;i<gc-1;i++){let x=0;for(let r=0;r<n;r++)for(let j=0;j<n;j++)if(j%gc===i)x|=1<<(r*n+j);masks.push(x)}return masks}
for(let n=2;n<=4;n++){
 let a=Array.from({length:n},(_,i)=>i),ps=perm(a),mats=ps.map(p=>bm(p,n)),valid=new Set(mats),all=(1<<(n*n))-1;
 for(let gr=1;gr<=n;gr++)for(let gc=1;gc<=n;gc++){
  let sm=statMasks(n,gr,gc),target=sm.map(m=>pop(m&mats[0])),exists=false;
  for(let x=0;x<=all;x++)if(!valid.has(x)&&sm.every((m,j)=>pop(m&x)===target[j])){exists=true;break}
  ck(exists===(gr<n||gc<n),"support");counts.normalization_checks++;
 }
 for(let k=1;k<=Math.floor(n/2);k++){
  let ms=match(a,k),N=ps.length,V=N*ms.length*2**k;
  for(let trial=0;trial<18;trial++){
   let gr=trial<3?1:1+rng(n),gc=trial<3?1:1+rng(n), sm=trial===0?[]:statMasks(n,gr,gc), h=sm.length, target=sm.map(m=>pop(m&mats[0])), L=Math.min(2**k,(2*k+1)**h);
   let r=trial<3?1:1+rng(4),rs=[];
   for(let j=0;j<r;j++){let c;if(trial<3)c=(1<<(Math.floor(n/2)*n))-1;else do{c=rng(all+1)}while(Math.min(pop(c),n*n-pop(c))<Math.ceil(n*n/3));let A=new Set(),B=new Set();for(let x of mats){if(trial<3||rng(3))A.add(x&c);if(trial<3||rng(3))B.add(x&(all^c))}rs.push({c,A,B})}
   const label=x=>rs.findIndex(z=>z.A.has(x&z.c)&&z.B.has(x&(all^z.c)));
   const labels=mats.map(label),sizes=Array(r).fill(0);for(let l of labels)if(l>=0)sizes[l]++;
   let joint=Array(r).fill(0),col=Array(r).fill(0),bad=0,actual=0;
   for(let i=0;i<N;i++)for(let M of ms){
    let p=ps[i],P=mats[i],l=labels[i],blocks=M.map(([a,b])=>[a*n+p[a],a*n+p[b],b*n+p[a],b*n+p[b]]),bmask=blocks.map(b=>b.reduce((x,z)=>x|(1<<z),0));
    for(let v=0;v<2**k;v++){
     counts.virtual_pairs++;if(l<0)continue;let c=rs[l].c,q=p.slice();M.forEach(([a,b],j)=>{if(v>>j&1)[q[a],q[b]]=[q[b],q[a]]});let Q=bm(q,n),H=(P&c)|(Q&(all^c));
     if(valid.has(H))col[l]++;
     if(label(Q)===l&&sm.every(m=>pop(m&c&P)===pop(m&c&Q))){joint[l]++;if(!valid.has(H)){bad++;counts.margin_witnesses++;ck(label(H)>=0&&sm.every((m,j)=>pop(m&H)===target[j]),"margin hybrid")}}
    }
    for(let v=0;v<17**k;v++){counts.actual_tokens++;let H=P,z=v;for(let j=0;j<k;j++){let d=z%17;z=Math.floor(z/17);if(d){H&=~bmask[j];for(let b=0;b<4;b++)if((d-1)>>b&1)H|=1<<blocks[j][b]}}
     if(!valid.has(H)&&label(H)>=0&&sm.every((m,j)=>pop(m&H)===target[j]))actual++;
    }
   }
   for(let j=0;j<r;j++)ck(joint[j]*N*N*L>=sizes[j]*sizes[j]*V,"margin orbit energy");
   ck(actual>=bad,"margin token injection");
   let lower=0;for(let j=0;j<r;j++)lower+=Math.max(0,sizes[j]*sizes[j]*V-col[j]*N*N*L);
   ck(actual*N*N*L>=lower,"margin profile");counts.profile_checks++;counts.unions++;
  }
 }
 // Row-only and column-only promise controls: validity of opposite margin is sufficient.
 for(let x=0;x<=all;x++){
  let row=a.every(i=>{let z=0;for(let j=0;j<n;j++)z+=bit(x,n,i,j);return z===1}),col=a.every(j=>{let z=0;for(let i=0;i<n;i++)z+=bit(x,n,i,j);return z===1});
  ck((row&&col)===valid.has(x),"row/col control");counts.degenerate_controls++;
 }
}
return counts
}
console.log(JSON.stringify(audit(),null,2));
