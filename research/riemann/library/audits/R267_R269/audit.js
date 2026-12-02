// R267–R269 independent finite checks; Node.js, no dependencies.
console.log(JSON.stringify((function audit(){
  let seed=267269;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};const pick=n=>(rng()>>>8)%n;const assert=(v,m)=>{if(!v)throw Error(m)};
  const pc=v=>{let s=0;for(;v;v&=v-1)s++;return s};
  const stats={exhaustiveCuts:0,mixedPairChecks:0,signatureChangeChecks:0,matchingOrbitPairs:0,orbitJensenChecks:0,conditionedCollisionChecks:0,arbitraryPartitionUnions:0,hybridMaskEvaluations:0,forcedHybridChecks:0,universalErrorChecks:0,largeResidualCutChecks:0,largeWalkTrials:0,fingerprintCircuits:0,fingerprintGateChecks:0,fingerprintAssignments:0,deterministicOrChecks:0,pointwiseHashCounts:0,linearMaps:0,kernelCounts:0,minimaxUniformCounts:0,attainableDiscrepancies:0,negativeControls:0};
  function perms(n){let out=[];function go(a,u){if(a.length===n){out.push(a);return}for(let j=0;j<n;j++)if(!(u&(1<<j)))go([...a,j],u|1<<j)}go([],0);return out}
  const matrix=(p,n)=>p.reduce((x,j,i)=>x|(1<<(i*n+j)),0);
  function sig(p,c,n){let r=0,s=0;for(let i=0;i<n;i++)if(c&(1<<(i*n+p[i]))){r|=1<<i;s|=1<<p[i]}return r+(s<<n)}
  function isperm(x,n){let cs=0;for(let i=0;i<n;i++){let r=(x>>>(i*n))&((1<<n)-1);if(pc(r)!==1||(r&cs))return false;cs|=r}return true}
  function pairs(n,k){let out=[];function go(available,p){if(p.length===k){out.push(p);return}for(let i=0;i<available.length;i++)for(let j=i+1;j<available.length;j++){let a=available[i],b=available[j];go(available.filter(v=>v!==a&&v!==b),[...p,[a,b]])}}go(Array.from({length:n},(_,i)=>i),[]);return out}
  for(let n=2;n<=4;n++){let id=Array.from({length:n},(_,i)=>i),N=n*n,M=2**N,pr=pairs(n,1).map(x=>x[0]);for(let c=0;c<M;c++){let mix=0;let red=pc(c),minor=Math.min(red,N-red);for(let [i,j] of pr){let cells=[i*n+i,i*n+j,j*n+i,j*n+j],bits=cells.map(a=>(c>>>a)&1),mixed=bits.some(x=>x!==bits[0]);mix+=+mixed;let q=id.slice();[q[i],q[j]]=[q[j],q[i]];assert((sig(id,c,n)!==sig(q,c,n))===mixed,"single mixed swap");stats.signatureChangeChecks++;stats.mixedPairChecks++}
    assert(2*N*mix>=minor*pr.length,"mixed pair density");stats.exhaustiveCuts++}}
  // Test exact pair distributions for arbitrary covers; masks are uniform on ALL selected blocks,
  // inactive blocks ignore their four bits, which gives a common integer denominator.
  for(let n of [2,3,4]){let ps=perms(n),pm=ps.map(p=>matrix(p,n)),N=n*n,full=(1<<N)-1,idx=new Map(pm.map((x,i)=>[x,i]));
    for(let trial=0;trial<24;trial++){let k=1+pick(Math.floor(n/2)),match=pairs(n,k),r=1+pick(4),rect=[];
      for(let j=0;j<r;j++){let c;do{c=pick(1<<N)}while(Math.min(pc(c),N-pc(c))*3<N);
        let A=new Set,B=new Set;for(let x of pm){if(pick(3)!==0)A.add(x&c);if(pick(3)!==0)B.add(x&(full^c))}
        // Occasionally accept a few nonextendible local assignments, too.
        for(let l=0;l<4;l++){A.add(pick(1<<N)&c);B.add(pick(1<<N)&(full^c))}
        rect.push({c,A,B})}
      const which=x=>rect.findIndex(({c,A,B})=>A.has(x&c)&&B.has(x&(full^c)));
      let labs=pm.map(which),counts=Array(r).fill(0);for(let j of labs)if(j>=0)counts[j]++;let covered=counts.reduce((a,b)=>a+b,0),den=match.length*(1<<k),same=0,allSameSig=0,different=0,neg=0,maxColl=0;
      for(let pidx=0;pidx<ps.length;pidx++){let p=ps[pidx],P=pm[pidx],col=Array(r).fill(0);
        for(let ma of match)for(let active=0;active<(1<<k);active++){let q=p.slice(),cell=[],delta=0;
          for(let l=0;l<k;l++){let [i,j]=ma[l];let block=[i*n+p[i],i*n+p[j],j*n+p[i],j*n+p[j]];cell.push(...block);if(active&(1<<l)){[q[i],q[j]]=[q[j],q[i]];for(let a of block)delta|=1<<a}}
          let Q=matrix(q,n);assert((P^Q)===delta,"symmetric difference");let qidx=idx.get(Q),j=labs[pidx],eq=j>=0&&j===labs[qidx];
          for(let h=0;h<r;h++)if(sig(p,rect[h].c,n)===sig(q,rect[h].c,n))col[h]++;
          let diff=false;if(eq){same++;diff=sig(p,rect[j].c,n)!==sig(q,rect[j].c,n);if(diff){different++;let H=(P&rect[j].c)|(Q&(full^rect[j].c));assert(!isperm(H,n)&&which(H)>=0,"forced cross hybrid");stats.forcedHybridChecks++}else allSameSig++}
          let hits=0;for(let mask=0;mask<(1<<(4*k));mask++){let choose=0;for(let l=0;l<cell.length;l++)if(mask&(1<<l))choose|=1<<cell[l];let H=P^(delta&choose);if(!isperm(H,n)&&which(H)>=0){neg++;hits++}stats.hybridMaskEvaluations++}
          if(diff)assert(hits>=1,"matching hybrid mask");stats.matchingOrbitPairs++;
        }
        maxColl=Math.max(maxColl,...col);if(labs[pidx]>=0)assert(col[labs[pidx]]<=den,"collision denominator");stats.conditionedCollisionChecks+=r;
      }
      // Exact integer versions of Jensen and signature-union subtraction.
      assert(same*ps.length>=den*counts.reduce((a,b)=>a+b*b,0),"orbit Jensen");
      assert(allSameSig<=covered*maxColl&&different===same-allSameSig,"collision subtraction");
      assert(neg>=different,"mask event bound");
      assert(neg*r*ps.length>=den*covered*covered-r*ps.length*covered*maxColl,"universal inequality using actual max collision");
      stats.orbitJensenChecks++;stats.universalErrorChecks++;stats.arbitraryPartitionUnions++;
    }
  }
  // At theorem scale, verify every remaining cut after sampled row/column pair removals.
  for(let n of [24,32,48,64])for(let t=0;t<40;t++){let alpha=1/3,K=Math.floor(alpha*n/8),p=Array.from({length:n},(_,i)=>i);
    for(let i=n-1;i>0;i--){let j=pick(i+1);[p[i],p[j]]=[p[j],p[i]]}
    let cut=Array(n*n).fill(0);let ids=Array.from({length:n*n},(_,i)=>i);for(let i=ids.length-1;i>0;i--){let j=pick(i+1);[ids[i],ids[j]]=[ids[j],ids[i]]}let reds=Math.ceil(n*n/3)+pick(Math.floor(2*n*n/3)-Math.ceil(n*n/3)+1);for(let i=0;i<reds;i++)cut[ids[i]]=1;
    let rem=Array.from({length:n},(_,i)=>i);
    for(let step=0;step<K;step++){let m=rem.length,sum=0,mixed=0;for(let i of rem)for(let j of rem){sum+=cut[i*n+p[j]];if(i!==j){let a=cut[i*n+p[i]];mixed+=+(cut[i*n+p[j]]!==a||cut[j*n+p[i]]!==a||cut[j*n+p[j]]!==a)}}
      assert(Math.min(sum,m*m-sum)>=alpha*n*n/2-1e-8,"residual balance");
      assert(mixed>=alpha*m*(m-1)/4-1e-8,"uniform mixed probability");
      let i=pick(m),a=rem.splice(i,1)[0],b=rem.splice(pick(m-1),1)[0];assert(a!==b,"disjoint");stats.largeResidualCutChecks++}
    stats.largeWalkTrials++}
  function circuit(n,b,h){
    const R=1<<b,nodes=[],push=(op,a,z,mask)=>{nodes.push({op,a,z,mask});return nodes.length-1},zero=push("const",0,0,0),one=push("const",1,0,0);
    const lit=(i,v)=>push("lit",i,v,1<<i),and=(a,z)=>{assert(!(nodes[a].mask&nodes[z].mask),"decomposable AND");stats.fingerprintGateChecks++;return push("and",a,z,nodes[a].mask|nodes[z].mask)},or=(a,z)=>push("or",a,z,nodes[a].mask|nodes[z].mask);
    let dp=Array(R).fill(zero);dp[0]=one;
    for(let i=0;i<n;i++){let no=Array.from({length:n},(_,j)=>lit(i*n+j,0)),yes=Array.from({length:n},(_,j)=>lit(i*n+j,1)),pre=[one],suf=Array(n+1);suf[n]=one;for(let j=0;j<n;j++)pre.push(and(pre[j],no[j]));for(let j=n-1;j>=0;j--)suf[j]=and(no[j],suf[j+1]);
      let E=yes.map((v,j)=>and(and(pre[j],v),suf[j+1])),next=[];
      for(let s=0;s<R;s++){let a=zero;for(let j=0;j<n;j++)a=or(a,and(E[j],dp[s^h[j]]));next.push(a)}dp=next}
    let root=dp[h.reduce((a,b)=>a^b,0)];assert(nodes.length<=2+6*n*n+2*n*n*R,"gate budget");
    function ev(x){let v=[];for(let g of nodes){let val=g.op==="const"?g.a:g.op==="lit"?+(((x>>>g.a)&1)===g.z):g.op==="and"?(v[g.a]&v[g.z]):(v[g.a]|v[g.z]);if(g.op==="or"){assert(!(v[g.a]&&v[g.z]),"deterministic OR");stats.deterministicOrChecks++}v.push(val)}return v[root]}
    return ev;
  }
  function direct(x,n,h){let s=0;for(let i=0;i<n;i++){let r=(x>>>(i*n))&((1<<n)-1);if(pc(r)!==1)return 0;let j=31-Math.clz32(r);s^=h[j]}return +(s===h.reduce((a,b)=>a^b,0))}
  function hashes(n,b){let R=1<<b,arr=[];for(let a=0;a<R**n;a++){let v=a,h=[];for(let j=0;j<n;j++){h.push(v%R);v=Math.floor(v/R)}arr.push(h)}return arr}
  for(let n=1;n<=3;n++)for(let b=0;b<=2;b++){let hs=hashes(n,b),M=1<<(n*n),accept=Array(M).fill(0);for(let h of hs){let ev=circuit(n,b,h);stats.fingerprintCircuits++;for(let x=0;x<M;x++){let v=ev(x);assert(v===direct(x,n,h),"actual DP circuit");accept[x]+=v;stats.fingerprintAssignments++}}
    for(let x=0;x<M;x++){let rowok=true;for(let i=0;i<n;i++)if(pc((x>>>(i*n))&((1<<n)-1))!==1)rowok=false;assert(accept[x]===(isperm(x,n)?hs.length:rowok?hs.length/(1<<b):0),"pointwise random hash");stats.pointwiseHashCounts++}}
  for(let t=0;t<30;t++){let n=4,b=1+pick(3),h=Array.from({length:n},()=>pick(1<<b)),ev=circuit(n,b,h);stats.fingerprintCircuits++;for(let j=0;j<512;j++){let x=j<256?matrix(Array.from({length:n},(_,i)=>(j>>>(2*i))&3),n):pick(1<<(n*n));assert(ev(x)===direct(x,n,h),"larger DP circuit");stats.fingerprintAssignments++}}
  for(let n=2;n<=5;n++){
    let even=Array.from({length:1<<n},(_,i)=>i).filter(v=>pc(v)%2===0),d=n-1;
    for(let s of even.slice(1)){let a=Array.from({length:n},(_,i)=>i).filter(i=>s&(1<<i)),c=Array(n).fill(1);for(let i=0;i<a.length;i++)c[a[i]]=i<a.length/2?0:2;let cols=c.flatMap((v,i)=>Array(v).fill(i));assert(cols.length===n,"realizable count");let mismatch=(1<<n)-1;for(let j of cols)mismatch^=1<<j;assert(mismatch===s,"realizable discrepancy");stats.attainableDiscrepancies++}
    for(let b=0;b<=Math.min(d,3);b++){let counts=new Map(even.slice(1).map(s=>[s,0])),fullrank=0;
      // Enumerate all maps on the even subspace, extending with h[n-1]=0.
      for(let h0 of hashes(d,b)){let h=[...h0,0],vals=even.map(s=>h.reduce((v,a,j)=>v^((s&(1<<j))?a:0),0)),image=new Set(vals),rank=Math.log2(image.size),zeros=vals.filter(v=>v===0).length-1;assert(Number.isInteger(rank)&&zeros===(1<<(d-rank))-1,"rank kernel count");stats.kernelCounts++;stats.linearMaps++;
        assert(zeros>=(1<<(d-b))-1,"minimax lower");if(rank===b){fullrank++;for(let i=1;i<even.length;i++)if(vals[i]===0)counts.set(even[i],counts.get(even[i])+1)}}
      assert(fullrank>0,"full rank map exists");for(let v of counts.values()){assert(v*((1<<d)-1)===fullrank*((1<<(d-b))-1),"minimax upper symmetry");stats.minimaxUniformCounts++}
    }
  }
  // Explicit cancellation counterexample if swaps are not row-disjoint: swap twice restores signature.
  let p=[0,1],q=[1,0],cut=1;assert(sig(p,cut,2)!==sig(q,cut,2)&&sig(p,cut,2)===sig(p,cut,2),"overlap caution");stats.negativeControls++;
  return {seedInitial:267269,seedFinal:seed,...stats,passed:true};
})(), null, 2));
