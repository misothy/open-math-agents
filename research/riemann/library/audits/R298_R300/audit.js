// R298–R300 audit: domain optimizer, value-policy symmetrization, actual gate emitter
function audit(){
const range=n=>Array.from({length:n},(_,i)=>i), bits=s=>{let b=[];for(let x=s;x;x&=x-1)b.push(x&-x);return b}, idx=b=>31-Math.clz32(b), pc=s=>bits(s).length, min=a=>a.reduce((x,y)=>Math.min(x,y),Infinity);
let seed=298300;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
const stats={seed:298300,dpBrute:0,domainPolicies:0,weightedCases:0,valuePolicies:0,exhaustiveValuePolicies:0,averagingChecks:0,vertexCoverGraphs:0,vertexCoverDAGs:0,commonCoreCases:0,gateDAGs:0,assignmentChecks:0,emittedStates:0,exactCostChecks:0,strictDAGs:0,fixedVertices:0,optimalVertices:0,negativeControls:0};
function product(Q,S){return bits(S).reduce((p,b)=>p*Q[idx(b)],1)}
function cost(Q,O,E,S,b){return product(Q,(E|O)^S)*(S?2*Q[idx(b)]-1:1)}
function closure(Q,O,E,T,policy){let seen=new Set(),sum=0;for(let t of T){let s=t;for(;;){if(seen.has(s))break;seen.add(s);let b=s?policy(s):0;if(s&&(!bits(s).includes(b)))throw Error("illegal choice");sum+=cost(Q,O,E,s,b);if(!s)break;s^=b}}return {sum,seen}}
function optimize(Q,O,E,raw){
let T=[...new Set(raw)],full=(1<<T.length)-1,memo=new Map(),choice=new Map(),maskKey=(v,j)=>`${v}/${j}`;
function dp(v,j){
if(!j)return 0;
for(let z of bits(j))if(T[idx(z)]===v)j^=z;
if(!j)return 0;
let key=maskKey(v,j);if(memo.has(key))return memo.get(key);
let common=O;for(let z of bits(j))common&=T[idx(z)];if(v&~common)return Infinity;
let best=Infinity,dec=null;
for(let l=(j-1)&j;l;l=(l-1)&j){if(!(l&(j&-j)))continue;let c=dp(v,l)+dp(v,j^l);if(c<best){best=c;dec=["split",l]}}
for(let b of bits(common&~v)){let u=v|b,c=cost(Q,O,E,u,b)+dp(u,j);if(c<best){best=c;dec=["edge",b]}}
memo.set(key,best);choice.set(key,dec);return best;
}
let value=cost(Q,O,E,0,0)+dp(0,full),policy=new Map();
function trace(v,j){for(let z of bits(j))if(T[idx(z)]===v)j^=z;if(!j)return;let d=choice.get(maskKey(v,j));if(!d)throw Error("trace failed");if(d[0]==="split"){trace(v,d[1]);trace(v,j^d[1])}else{let u=v|d[1];if(!policy.has(u))policy.set(u,d[1]);trace(u,j)}}
trace(0,full);let check=closure(Q,O,E,T,s=>policy.get(s));if(check.sum!==value)throw Error("DP reconstruction");return {value,policy,seen:check.seen};
}
function brute(Q,O,E,T){
let ss=[];for(let s=O;s;s=(s-1)&O)if(pc(s)>1)ss.push(s);
let p=new Map(),best=Infinity;function rec(i){if(i===ss.length){stats.domainPolicies++;best=Math.min(best,closure(Q,O,E,T,s=>p.get(s)||s).sum);return}let s=ss[i];for(let b of bits(s)){p.set(s,b);rec(i+1)}}rec(0);return best;
}
function assignments(Q,S){let out=[Q.map(()=>-1)];for(let b of bits(S)){let i=idx(b);out=out.flatMap(a=>range(Q[i]).map(v=>{let c=a.slice();c[i]=v;return c}))}return out}
function trim(a,S){return a.map((v,i)=>S&(1<<i)?v:-1)}
function domain(a){return a.reduce((s,v,i)=>v<0?s:s|(1<<i),0)}
const ctx=a=>a.join(",");
function valueCheck(Q,O,E,T,p,opt){
let seen=new Map(),sum=0;
function visit(a){let k=ctx(a);if(seen.has(k))return;let S=O&~domain(a),b=S?p.get(k):0;if(S&&!bits(S).includes(b))throw Error("bad value policy");seen.set(k,b);sum+=S?2*Q[idx(b)]-1:1;if(S)for(let v=0;v<Q[idx(b)];v++){let c=a.slice();c[idx(b)]=v;visit(c)}}
for(let s of T)for(let a of assignments(Q,(E|O)^s))visit(a);
let total=0,all=assignments(Q,E|O);
for(let a of all){let v=closure(Q,O,E,T,s=>p.get(ctx(trim(a,(E|O)^s)))).sum;if(v<opt)throw Error("slice below domain optimum");total+=v}
if(total!==sum*all.length||sum<opt)throw Error("averaging identity");stats.averagingChecks++;return sum;
}
for(let i=0;i<220;i++){
let k=1+rng(4),O=(1<<k)-1,Q=range(k).map(()=>2+rng(3)),T=[...new Set(range(1+rng(Math.min(5,1<<k))).map(()=>rng(1<<k)))];
let o=optimize(Q,O,0,T);if(o.value!==brute(Q,O,0,T))throw Error("brute domain optimum");stats.dpBrute++;stats.weightedCases++;
if(k<=3){let all=[];for(let s=O;s;s=(s-1)&O)for(let a of assignments(Q,O^s))all.push([s,ctx(a)]);for(let z=0;z<6;z++){let p=new Map(all.map(([s,a])=>[a,bits(s)[rng(pc(s))]]));valueCheck(Q,O,0,T,p,o.value);stats.valuePolicies++}}
}
for(let q of [[2,2,2],[2,3,2]])for(let T of [[7],[3,5,6],[7,1],[0,3,6]]){
let O=7,opt=optimize(q,O,0,T).value,p=new Map(),free=[];for(let s=O;s;s=(s-1)&O)for(let a of assignments(q,O^s)){if(pc(s)===1)p.set(ctx(a),s);else free.push([s,ctx(a)])}
let best=Infinity;function loop(i){if(i===free.length){best=Math.min(best,valueCheck(q,O,0,T,p,opt));stats.exhaustiveValuePolicies++;return}let [s,a]=free[i];for(let b of bits(s)){p.set(a,b);loop(i+1)}}loop(0);if(best!==opt)throw Error("value optimum");
}
function vertexCover(n,edges){let best=n;for(let s=0;s<(1<<n);s++)if(edges.every(e=>s&e))best=Math.min(best,pc(s));return best}
for(let n=2;n<=5;n++){
let all=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)all.push((1<<i)|(1<<j));
for(let m=1;m<(1<<all.length);m++){let edges=all.filter((_,i)=>m&(1<<i)),Q=range(n).map(()=>2),O=(1<<n)-1,tau=vertexCover(n,edges);
let o=optimize(Q,O,0,edges).value;if(o!==2**n+3*2**(n-2)*edges.length+3*2**(n-1)*tau)throw Error("VC formula");stats.vertexCoverGraphs++}
}
for(let N of [2,3,4,5,8,12,16]){let r=Math.ceil(Math.log2(N)),k=N+r,O=(1<<k)-1,R=(1<<r)-1,Q=range(k).map(()=>2),T=range(N).map(i=>R|(1<<(r+i)));
let bad=closure(Q,O,0,T,s=>s&-s).sum,good=closure(Q,O,0,T,s=>(s&~R)?(s&~R)&-(s&~R):s&-s).sum;
let wantGood=2**k+3*(N*2**(k-r-1)+range(r).reduce((a,i)=>a+2**(k-i-1),0)),wantBad=2**k+3*N*range(r+1).reduce((a,i)=>a+2**(k-i-1),0);
if(good!==wantGood||bad!==wantBad||bad/good<N/3)throw Error("core family");stats.commonCoreCases++}
function dag(Q,mod,G,root,optimal){
let k=Q.length,ALL=(1<<k)-1,V=[],O=[];
for(let g of G){let s=g.op==="var"?1<<g.i:g.op==="const"?0:V[g.a]|V[g.b];V.push(s);O.push(g.op==="*"?V[g.a]&V[g.b]:0)}
let D=G.map(()=>new Set());D[root].add(0);for(let j=root;j>=0;j--){let g=G[j];if(g.a===undefined)continue;for(let A of D[j])for(let u of [g.a,g.b])D[u].add((A|O[j])&V[u])}
let policies=G.map(()=>new Map()),pred=2*Q.reduce((s,q)=>s+q-1,0)+mod,ownExpected=G.map(()=>0),expectedContexts=G.map(()=>new Set());
for(let j=0;j<=root;j++){let g=G[j];if(g.op==="*"){
let groups=new Map();for(let A of D[j]){let E=A&~O[j];if(!groups.has(E))groups.set(E,[]);groups.get(E).push(O[j]&~A)}
for(let [E,T] of groups){let p=optimal?optimize(Q,O[j],E,T).policy:null;let f=s=>p?p.get(s):s&-s;let c=closure(Q,O[j],E,T,f);ownExpected[j]+=c.sum;for(let s of c.seen){let A=(E|O[j])^s;if(s)policies[j].set(A,f(s));for(let a of assignments(Q,A))expectedContexts[j].add(ctx(a))}}
}else{for(let A of D[j]){if(g.a!==undefined)ownExpected[j]+=product(Q,A);for(let a of assignments(Q,A))expectedContexts[j].add(ctx(a))}}
pred+=ownExpected[j]}
let H=[],supp=[],owned=G.map(()=>0);function emit(g,s,owner=-1){let id=H.length;H.push(g);supp.push(s);if(owner>=0)owned[owner]++;if(g.op==="*"&&(supp[g.a]&supp[g.b]))throw Error("not block disjoint");return id}
let constants=range(mod).map(v=>emit({op:"const",v},0)),vars=Q.map((q,i)=>range(q-1).map(z=>emit({op:"var",i,z:z+1},1<<i))),L=Q.map((q,i)=>{let z=constants[1];for(let v of vars[i])z=emit({op:"-",a:z,b:v},1<<i);return [z,...vars[i]]});
const binary=(op,a,b,j)=>emit({op,a,b},supp[a]|supp[b],j);
let memo=G.map(()=>new Map());
function compile(j,a){a=trim(a,V[j]);let key=ctx(a);if(memo[j].has(key))return memo[j].get(key);let g=G[j],A=domain(a),id;
if(g.op==="const")id=constants[g.v%mod];else if(g.op==="var")id=a[g.i]<0?vars[g.i][g.z-1]:constants[+(a[g.i]===g.z)];else if(g.op!=="*")id=binary(g.op,compile(g.a,a),compile(g.b,a),j);else if(!(O[j]&~A))id=binary("*",compile(g.a,a),compile(g.b,a),j);else{let b=policies[j].get(A);if(!b)throw Error("missing policy");let i=idx(b);for(let v=0;v<Q[i];v++){let c=a.slice();c[i]=v;let t=binary("*",L[i][v],compile(j,c),j);id=v===0?t:binary("+",id,t,j)}}
if(supp[id]&~(V[j]&~A))throw Error("support leakage");memo[j].set(key,id);return id;}
let out=compile(root,Q.map(()=>-1));if(H.length!==pred)throw Error("exact emitted count");
for(let j=0;j<=root;j++){if(owned[j]!==ownExpected[j]||memo[j].size!==expectedContexts[j].size||[...memo[j].keys()].some(s=>!expectedContexts[j].has(s)))throw Error("per gate accounting");stats.emittedStates+=memo[j].size}
stats.exactCostChecks++;
function evalG(G,root,a){let v=[];for(let g of G){let x=g.op==="const"?g.v:g.op==="var"?+(a[g.i]===g.z):g.op==="+"?v[g.a]+v[g.b]:g.op==="-"?v[g.a]-v[g.b]:v[g.a]*v[g.b];v.push(((x%mod)+mod)%mod)}return v[root]}
for(let a of assignments(Q,ALL)){if(evalG(G,root,a)!==evalG(H,out,a))throw Error("emitted semantics");stats.assignmentChecks++}
return {size:H.length,own:owned};
}
for(let z=0;z<260;z++){let k=1+rng(4),Q=range(k).map(()=>2+rng(2)),mod=[2,3,5,6,7][rng(5)],G=[];for(let i=0;i<k;i++)for(let j=1;j<Q[i];j++)G.push({op:"var",i,z:j});G.push({op:"const",v:rng(mod)});for(let i=0;i<9;i++)G.push({op:["+","-","*"][rng(3)],a:rng(G.length),b:rng(G.length)});
let a=dag(Q,mod,G,G.length-1,false),b=dag(Q,mod,G,G.length-1,true);if(b.size>a.size)throw Error("global regression");stats.gateDAGs++;stats.strictDAGs+=+(b.size<a.size);stats.fixedVertices+=a.size;stats.optimalVertices+=b.size;}
for(let n=2;n<=5;n++)for(let z=0;z<25;z++){
let Q=range(n).map(()=>2),G=range(n).map(i=>({op:"var",i,z:1})),add=(op,a,b)=>(G.push({op,a,b}),G.length-1),sum=xs=>xs.length?xs.reduce((a,b)=>add("+",a,b)):(G.push({op:"const",v:1}),G.length-1),p=sum(range(n)),g=add("*",p,p),edges=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rng(2))edges.push((1<<i)|(1<<j));if(!edges.length)edges.push(3);
let h=edges.map(e=>add("*",g,sum(range(n).filter(i=>!(e&(1<<i)))))),r=sum(h),a=dag(Q,3,G,r,false),b=dag(Q,3,G,r,true),want=2**n+3*2**(n-2)*edges.length+3*2**(n-1)*vertexCover(n,edges);
if(b.own[g]!==want||b.size>a.size)throw Error("actual VC DAG");stats.vertexCoverDAGs++;stats.gateDAGs++;stats.strictDAGs+=+(b.size<a.size);stats.fixedVertices+=a.size;stats.optimalVertices+=b.size;}
let ctr=optimize([2,2,2],7,0,[3,5,6]).value;let rejected=false;try{closure([2,2,2],7,0,[3,5,6],()=>1)}catch(e){if(e.message!=="illegal choice")throw e;rejected=true}if(!rejected)throw Error("bad control");stats.negativeControls++;
return stats;
}
console.log(JSON.stringify(audit(),null,2));
