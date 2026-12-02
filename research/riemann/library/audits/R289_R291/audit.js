function audit(){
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
let state=289291;function rng(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n}const key=(...x)=>x.join(",");
let checks=0,coords=0,strict=0,common=0,residual=0,allFlags=0,naivePairs=0,expectedMult=0,instances=0;
function check(U,V,W,m,a,b,c,h){
let D=decomp(U,V,W,m),J=E(D.J),X=E(D.X),Y=E(D.Y),Z=E(D.Z),K=range(2**D.K.length).map(t=>D.K.reduce(([u,v],[p,q],i)=>t&(2**i)?[u^p,v^q]:[u,v],[0n,0n]));
let j=D.J.length,na=2**a,nb=2**b,nc=2**c,nh=2**h,sp=J.length*nh;
let SW=new Set(E(W)),pairs=[];for(let u of E(U))for(let v of E(V))if(SW.has(u^v))pairs.push([u,v]);
let Kp=new Set(pairs.map(p=>p[0])),Kq=new Set(pairs.map(p=>p[1])),Ks=new Set(pairs.map(p=>p[0]^p[1]));let actual=new Set();
for(let [p,q] of K)for(let x of X)for(let y of Y)for(let z of Z)for(let f of J)for(let g of J){let k=key(p^x^y^f,q^x^z^g);if(actual.has(k))throw Error("duplicate triple");actual.add(k)}
if(actual.size!==pairs.length||pairs.some(p=>!actual.has(key(...p))))throw Error("triple coverage");coords+=actual.size;
let F=new Map(),G=new Map();
for(let u of Kp)for(let A of range(na))for(let B of range(nb))for(let H of range(nh))F.set(key(u,A,B,H),BigInt(rng(9)-4));
for(let v of Kq)for(let A of range(na))for(let C of range(nc))for(let H of range(nh))G.set(key(v,A,C,H),BigInt(rng(9)-4));
let ref=new Map();for(let [u,v] of pairs)for(let A of range(na))for(let A2 of range(na))if((A|A2)===na-1)for(let B of range(nb))for(let C of range(nc))for(let H of range(nh))for(let H2 of range(nh)){let k=key(u^v,B,C,H|H2);ref.set(k,(ref.get(k)||0n)+F.get(key(u,A,B,H))*G.get(key(v,A2,C,H2)));naivePairs++}
let out=new Map(),before=mults;
for(let [p,q] of K){
let f=range(Y.length*nb).map(row=>range(X.length*na).map(col=>{
let v=range(sp).map(i=>F.get(key(p^Y[Math.floor(row/nb)]^X[Math.floor(col/na)]^J[i%J.length],col%na,row%nb,Math.floor(i/J.length))));return trans(v,j,h)}));
let g=range(X.length*na).map(row=>range(Z.length*nc).map(col=>{
let v=range(sp).map(i=>G.get(key(q^X[Math.floor(row/na)]^Z[Math.floor(col/nc)]^J[i%J.length],row%na,col%nc,Math.floor(i/J.length))));return trans(v,j,h)}));
for(let x=0;x<X.length;x++)for(let bit=1;bit<na;bit*=2)for(let A=0;A<na;A++)if(!(A&bit))for(let col=0;col<Z.length*nc;col++)for(let i=0;i<sp;i++)g[x*na+A][col][i]+=g[x*na+(A|bit)][col][i];
let mats=range(sp).map(i=>mm(f.map(row=>row.map(v=>v[i])),g.map((row,k)=>g[Math.floor(k/na)*na+(na-1-k%na)].map(v=>v[i]))));
for(let row=0;row<Y.length*nb;row++)for(let col=0;col<Z.length*nc;col++){let vec=trans(mats.map(M=>M[row][col]),j,h,true);for(let i=0;i<sp;i++){let k=key(p^q^Y[Math.floor(row/nb)]^Z[Math.floor(col/nc)]^J[i%J.length],row%nb,col%nc,Math.floor(i/J.length));if(out.has(k))throw Error("duplicate parent");out.set(k,vec[i])}}
}
if(out.size!==Ks.size*nb*nc*nh)throw Error("output coverage");for(let [k,v] of out){if(v!==(ref.get(k)||0n))throw Error("join mismatch "+k);checks++}
let x=D.X.length+a,y=D.Y.length+b,z=D.Z.length+c,t=D.K.length+j+h,min=Math.min(x,y,z),exp=2**(t+x+y+z-3*min)*7**min;if(mults-before!==exp)throw Error("multiplication formula");expectedMult+=exp;if(min>0)strict++;if(j>0)common++;if(D.K.length>0)residual++;if(a*b*c*h)allFlags++;instances++;
}
let spaces=[];for(let mask=0;mask<8;mask++){let B=basis(range(3).filter(i=>mask&(1<<i)).map(i=>BigInt(i+1))),k=E(B).sort().join(",");if(!spaces.some(s=>s.k===k))spaces.push({k,B})}
for(let u of spaces)for(let v of spaces)for(let w of spaces)check(u.B,v.B,w.B,2,rng(2),rng(2),rng(2),rng(2));
for(let i=0;i<240;i++){let m=1+rng(4),sp=()=>basis(range(rng(m+2)).map(()=>BigInt(rng(2**m))));check(sp(),sp(),sp(),m,rng(2),rng(2),rng(2),rng(2))}
check([1n,2n,8n],[1n,4n,16n],[2n,4n,24n],5,1,1,1,1);
check([1n,2n],[1n,2n],[1n,2n],2,1,1,1,1);
return {seed:289291,instances,coords,checks,strict,common,residual,allFlags,naivePairs,mults,expectedMult}
}
console.log(JSON.stringify(audit(),null,2));
