// R295–297 audit: pinned R291 Gaussian/Strassen primitives, actual tree integration and structural tests.
function runAudit(){
const range=n=>Array.from({length:n},(_,i)=>i);
function extend(seed,vs){let p=new Map(),out=[];function add(v){while(v){let k=v.toString(2).length-1;if(p.has(k))v^=p.get(k);else{p.set(k,v);return true}}return false}for(let v of seed)if(!add(v))throw Error("dependent seed");for(let v of vs)if(add(v))out.push(v);return out}
const basis=vs=>extend([],vs);
function ker(cols){let p=new Map(),out=[];cols.forEach((v,i)=>{let r=v,t=1n<<BigInt(i);while(r){let k=r.toString(2).length-1;if(!p.has(k)){p.set(k,[r,t]);return}let [s,u]=p.get(k);r^=s;t^=u}out.push(t)});return out}
function lin(bs,t){let v=0n;for(let i=0;i<bs.length;i++)if(t&(1n<<BigInt(i)))v^=bs[i];return v}
const inter=(A,B)=>ker(A.concat(B)).map(t=>lin(A,t)), E=bs=>range(2**bs.length).map(i=>lin(bs,BigInt(i)));
function decomp(U,V,W,m){let J=inter(inter(U,V),W),X=extend(J,inter(U,V)),Y=extend(J,inter(U,W)),Z=extend(J,inter(V,W));let sh=BigInt(m),mask=(1n<<sh)-1n,pack=(u,v)=>u|(v<<sh);let seed=[...J.map(a=>pack(a,0n)),...J.map(a=>pack(0n,a)),...X.map(a=>pack(a,a)),...Y.map(a=>pack(a,0n)),...Z.map(a=>pack(0n,a))];let T=ker(U.concat(V,W)).map(t=>pack(lin(U,t),lin(V,t>>BigInt(U.length))));return {J,X,Y,Z,K:extend(seed,T).map(t=>[t&mask,t>>sh])}}
let mults=0;
function mm(A,B){let r=A.length,s=B.length,c=B[0].length;if(Math.min(r,s,c)===1)return range(r).map(i=>range(c).map(j=>A[i].reduce((z,v,k)=>{mults++;return z+v*B[k][j]},0n)));
let split=M=>{let h=M.length/2,w=M[0].length/2;return [M.slice(0,h).map(a=>a.slice(0,w)),M.slice(0,h).map(a=>a.slice(w)),M.slice(h).map(a=>a.slice(0,w)),M.slice(h).map(a=>a.slice(w))]},add=(A,B,sg=1n)=>A.map((a,i)=>a.map((v,j)=>v+sg*B[i][j]));
let [a,b,c0,d]=split(A),[e,f,g,h]=split(B),p=mm(add(a,d),add(e,h)),q=mm(add(c0,d),e),t=mm(a,add(f,h,-1n)),u=mm(d,add(g,e,-1n)),v=mm(add(a,b),h),w=mm(add(c0,a,-1n),add(e,f)),z=mm(add(b,d,-1n),add(g,h));
let tl=add(add(add(p,u),v,-1n),z),tr=add(t,v),bl=add(q,u),br=add(add(add(p,q,-1n),t),w);return tl.map((a,i)=>a.concat(tr[i])).concat(bl.map((a,i)=>a.concat(br[i])))}
function trans(v,j,h,inv=false){v=v.slice();for(let k=0;k<j+h;k++){let bit=2**k;for(let x=0;x<v.length;x++)if(!(x&bit)){let y=x|bit;if(k<j){let a=v[x],b=v[y];v[x]=a+b;v[y]=a-b}else v[y]+=inv?-v[x]:v[x]}}if(inv){let d=1n<<BigInt(j);v=v.map(a=>{if(a%d)throw Error("nonintegral inverse");return a/d})}return v}

return (function integration(){
const key=(u,m)=>`${u},${m}`, get=(T,u,m)=>T.get(key(u,m))||0n;
let seed=295297, rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
const bits=(M,n)=>range(n).filter(i=>M&(1<<i)), mask=xs=>xs.reduce((s,i)=>s|(1<<i),0), spread=(m,xs)=>xs.reduce((s,i,k)=>s|((m&(1<<k))?1<<i:0),0);
let stats={seed:295297,instances:0,originalComparisons:0,subtrees:0,tableEntries:0,joins:0,strict:0,common:0,residual:0,allFlags:0,inconsistent:0,emptyClauses:0,zeroVars:0,cutChecks:0,submodularChecks:0,rowChecks:0,optimalTrees:0,enumeratedTrees:0,expectedMult:0,controls:0};
function join(F,G,U,V,W,m,A,B,C,D){
let dec=decomp(U,V,W,m),J=E(dec.J),X=E(dec.X),Y=E(dec.Y),Z=E(dec.Z),K=range(2**dec.K.length).map(t=>dec.K.reduce(([u,v],[p,q],i)=>t&(2**i)?[u^p,v^q]:[u,v],[0n,0n]));
let j=dec.J.length,h=D.length,na=2**A.length,nb=2**B.length,nc=2**C.length,nh=2**h,sp=J.length*nh,out=new Map(),before=mults;
for(let [p,q] of K){
let f=range(Y.length*nb).map(row=>range(X.length*na).map(col=>trans(range(sp).map(i=>get(F,p^Y[Math.floor(row/nb)]^X[Math.floor(col/na)]^J[i%J.length],spread(col%na,A)|spread(row%nb,B)|spread(Math.floor(i/J.length),D))),j,h)));
let g=range(X.length*na).map(row=>range(Z.length*nc).map(col=>trans(range(sp).map(i=>get(G,q^X[Math.floor(row/na)]^Z[Math.floor(col/nc)]^J[i%J.length],spread(row%na,A)|spread(col%nc,C)|spread(Math.floor(i/J.length),D))),j,h)));
for(let x=0;x<X.length;x++)for(let bit=1;bit<na;bit*=2)for(let a=0;a<na;a++)if(!(a&bit))for(let col=0;col<Z.length*nc;col++)for(let i=0;i<sp;i++)g[x*na+a][col][i]+=g[x*na+(a|bit)][col][i];
let mats=range(sp).map(i=>mm(f.map(row=>row.map(v=>v[i])),g.map((row,k)=>g[Math.floor(k/na)*na+(na-1-k%na)].map(v=>v[i]))));
for(let row=0;row<Y.length*nb;row++)for(let col=0;col<Z.length*nc;col++){let vec=trans(mats.map(M=>M[row][col]),j,h,true);for(let i=0;i<sp;i++){let k=key(p^q^Y[Math.floor(row/nb)]^Z[Math.floor(col/nc)]^J[i%J.length],spread(row%nb,B)|spread(col%nc,C)|spread(Math.floor(i/J.length),D));if(out.has(k))throw Error("duplicate parent");out.set(k,vec[i]);}}
}
let x=dec.X.length+A.length,y=dec.Y.length+B.length,z=dec.Z.length+C.length,t=dec.K.length+j+h,d=Math.min(x,y,z),exp=2**(t+x+y+z-3*d)*7**d;
if(mults-before!==exp)throw Error("scalar count");
stats.expectedMult+=exp;stats.joins++;stats.strict+=+(d>0);stats.common+=+(j>0);stats.residual+=+(dec.K.length>0);stats.allFlags+=+(A.length*B.length*C.length*D.length>0);
return out;
}
function normalize(raw){let result=[];for(let clause of raw){let m=new Map(),taut=false;for(let [i,b] of clause){if(m.has(i)&&m.get(i)!==b)taut=true;m.set(i,b)}if(!taut)result.push([...m])}return result}
function support(clause){return mask(clause.map(([i])=>i))}
function sx(cols,assignment){return cols.reduce((s,c,i)=>s^((assignment&(1<<i))?c:0n),0n)}
function good(clause,x,S){return clause.some(([i,b])=>(S&(1<<i))&&(+!!(x&(1<<i))===b))}
function weight(weights,x,S){return weights.reduce((s,w,i)=>s*((S&(1<<i))?w[+!!(x&(1<<i))]:1n),1n)}
function oracle(cols,rhs,cs,ws){let n=cols.length,full=(1<<n)-1,sum=0n;for(let x=0;x<=full;x++)if(sx(cols,x)===rhs&&cs.every(c=>good(c,x,full)))sum+=weight(ws,x,full);return sum}
function makeTree(xs){if(xs.length===1)return xs[0];let k=1+rng(xs.length-1);return [makeTree(xs.slice(0,k)),makeTree(xs.slice(k))]}
function shuffle(xs){for(let i=xs.length-1;i>0;i--){let j=rng(i+1);[xs[i],xs[j]]=[xs[j],xs[i]]}return xs}
function solve(cols,rhs,raw,ws,m,tree){
let n=cols.length,full=(1<<n)-1,cs=normalize(raw);
if(cs.some(c=>!c.length)){stats.emptyClauses++;return 0n}
if(!n){stats.zeroVars++;return rhs===0n?1n:0n}
let witness=ker(cols.concat([rhs])).find(t=>t&(1n<<BigInt(n)));
if(witness===undefined){stats.inconsistent++;return 0n}
let x0=Number(witness&BigInt(full));if(sx(cols,x0)!==rhs)throw Error("translation witness");
cs=cs.map(c=>c.map(([i,b])=>[i,b^(+!!(x0&(1<<i)))]));
ws=ws.map((w,i)=>x0&(1<<i)?[w[1],w[0]]:w);
let supp=cs.map(support),span=S=>basis(bits(S,n).map(i=>cols[i])),cross=S=>range(cs.length).filter(i=>(supp[i]&S)&&(supp[i]&(full^S)));
function verify(S,T){
let K=new Set(E(inter(span(S),span(full^S)))),C=cross(S),inside=range(cs.length).filter(i=>(supp[i]&S)===supp[i]),want=new Map();
for(let x=S;;x=(x-1)&S){let u=sx(cols,x);if(K.has(u)&&inside.every(i=>good(cs[i],x,S))){let f=mask(C.filter(i=>good(cs[i],x,S))),k=key(u,f);want.set(k,(want.get(k)||0n)+weight(ws,x,S));}if(x===0)break}
for(let [k,v] of T)if(v!==(want.get(k)||0n))throw Error("partial table mismatch");
for(let [k,v] of want)if(v!==(T.get(k)||0n))throw Error("partial table missing");
stats.subtrees++;stats.tableEntries+=new Set([...want.keys(),...T.keys()]).size;
}
function visit(t){
let S,T;if(typeof t==="number"){S=1<<t;T=new Map();let K=new Set(E(inter(span(S),span(full^S)))),C=cross(S);
for(let x of [0,S]){let u=sx(cols,x);if(!K.has(u)||!cs.every((c,i)=>supp[i]!==S||good(c,x,S)))continue;
let k=key(u,mask(C.filter(i=>good(cs[i],x,S))));T.set(k,(T.get(k)||0n)+weight(ws,x,S));}}
else {let [P,F]=visit(t[0]),[Q,G]=visit(t[1]);if(P&Q)throw Error("overlap");S=P|Q;let R=full^S,A=[],B=[],C=[],D=[];
supp.forEach((s,i)=>{let p=!!(s&P),q=!!(s&Q),r=!!(s&R);if(p&&q&&r)D.push(i);else if(p&&q)A.push(i);else if(p&&r)B.push(i);else if(q&&r)C.push(i)});
T=join(F,G,span(P),span(Q),span(R),m,A,B,C,D);}
verify(S,T);return [S,T];
}
let [S,T]=visit(tree);if(S!==full)throw Error("incomplete tree");return get(T,0n,0);
}
function arrangement(cols,cs,m){let n=cols.length,groups=cols.map(c=>[c]),off=m;
for(let clause of cs){let vs=[...new Set(clause.map(([i])=>i))],last=0n;
for(let j=0;j<vs.length-1;j++){let v=1n<<BigInt(off++);groups[vs[j]].push(v);last^=v}
if(vs.length)groups[vs.at(-1)].push(last);}
return groups;
}
function cuts(cols,raw,m,doOpt){
let n=cols.length,full=(1<<n)-1,cs=normalize(raw);if(cs.some(c=>!c.length))return;
let gs=arrangement(cols,cs,m),allRank=basis(cols).length,rankAll=basis(gs.flat()).length,rank=(S,g)=>basis(bits(S,n).flatMap(i=>g[i])).length;
let weights=range(full+1).map(S=>{let a=rank(S,cols.map(c=>[c]))+rank(full^S,cols.map(c=>[c]))-allRank,c=cs.filter(cl=>{let h=support(cl);return (h&S)&&(h&(full^S))}).length;let z=rank(S,gs)+rank(full^S,gs)-rankAll;
if(a+c!==z)throw Error("arrangement mismatch");stats.cutChecks++;
let dup=cols.map(v=>v|((BigInt(v.toString(2).split("1").length%2)^1n)<<BigInt(m)));let ar=rank(S,dup.map(v=>[v]))+rank(full^S,dup.map(v=>[v]))-basis(dup).length;if(ar!==a)throw Error("row transform");stats.rowChecks++;
return z;});
for(let s=0;s<=full;s++){if(weights[s]!==weights[full^s])throw Error("asymmetry");for(let t=0;t<=full;t++){if(weights[s]+weights[t]<weights[s&t]+weights[s|t])throw Error("submodularity");stats.submodularChecks++}}
if(doOpt&&n>0){
let dp=Array(full+1).fill(0),part=Array(full+1).fill(0);
for(let S=1;S<=full;S++){if(!(S&(S-1))){dp[S]=weights[S];continue}let best=Infinity;
for(let L=(S-1)&S;L;L=(L-1)&S){if(!(L&(S&-S)))continue;let v=Math.max(weights[S],dp[L],dp[S^L]);if(v<best){best=v;part[S]=L}}dp[S]=best;}
function allTrees(S){if(!(S&(S-1)))return [weights[S]];let r=[];for(let L=(S-1)&S;L;L=(L-1)&S)if(L&(S&-S))for(let a of allTrees(L))for(let b of allTrees(S^L))r.push(Math.max(weights[S],a,b));return r}
let vals=allTrees(full);stats.enumeratedTrees+=vals.length;let best=vals.reduce((x,y)=>Math.min(x,y),Infinity);if(dp[full]!==best)throw Error("optimal tree mismatch");
function reconstructed(S){if(!(S&(S-1)))return weights[S];let L=part[S];return Math.max(weights[S],reconstructed(L),reconstructed(S^L))}
if(reconstructed(full)!==best)throw Error("tree reconstruction");stats.optimalTrees++;
}
}
function check(cols,rhs,raw,ws,m,trees=2,opt=false){
let n=cols.length,expected=oracle(cols,rhs,raw,ws);stats.instances++;
for(let i=0;i<trees;i++){let tree=n?makeTree(shuffle(range(n))):null;
if(solve(cols,rhs,raw,ws,m,tree)!==expected)throw Error("original brute force mismatch");stats.originalComparisons++;}
if(n<=7)cuts(cols,raw,m,opt);
}
for(let i=0;i<420;i++){
let n=1+rng(8),m=1+rng(4),cols=range(n).map(()=>BigInt(rng(2**m))),rhs=rng(5)?sx(cols,rng(2**n)):BigInt(rng(2**m)),
cs=range(rng(6)).map(()=>range(1+rng(n+1)).map(()=>[rng(n),rng(2)])),ws=range(n).map(()=>[BigInt(rng(7)-3),BigInt(rng(7)-3)]);
check(cols,rhs,cs,ws,m,2,i<90&&n<=6);
}
check([],0n,[],[],0,1);check([],1n,[],[],1,1);check([1n],0n,[[]],[[1n,1n]],1,1);stats.controls+=3;
check([1n,2n,8n,1n,4n,16n,2n,4n,24n],0n,[[[0,1],[3,1]],[[0,0],[6,1]],[[3,0],[6,0]],[[1,1],[4,0],[7,1]]],range(9).map(()=>[1n,2n]),5,8);
let pair=[1n,1n,2n,2n,4n,4n],cs=[[[0,1],[1,1]],[[2,1],[3,1]],[[4,1],[5,1]]];check(pair,0n,cs,range(6).map(()=>[1n,1n]),3,4,true);
if(stats.expectedMult!==mults)throw Error("total multiplication mismatch");
return {...stats,mults};
})();
}

console.log(JSON.stringify(runAudit(),null,2));
