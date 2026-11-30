// R302–R303: exact CRT/valuation and admissibility certificate; no simultaneous-prime witness claimed.
function audit(){
const J=Array.from({length:15},(_,i)=>i-7), P=[3,5,7,11,13], small=[13,8,9,8,12], mod=(a,m)=>(a%m+m)%m;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
function eg(a,b){if(!b)return [a,1n,0n];let [g,x,y]=eg(b,a%b);return [g,y,x-(a/b)*y]}
function vp(a,p){if(!a)throw Error("zero valuation");let e=0;while(a%p===0n){a/=p;e++}return e}
function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
let factors=J.map(j=>new Map([[2,1+vp(16n+BigInt(j),2n)]]));
let conditions=[[2,5,16n]];
for(let k=0;k<P.length;k++){let p=P[k],r=small[k],q=p**3;conditions.push([p,3,BigInt(r)]);for(let i=0;i<J.length;i++){let x=mod(BigInt(r+J[i]),BigInt(q));if(x===0n)throw Error("ambiguous valuation");let e=vp(x,BigInt(p));if(e)factors[i].set(p,e)}}
const tau=F=>[...F.values()].reduce((a,e)=>a*(e+1),1);
let fresh=17,pad=[];
for(let i=0;i<J.length;i++){let d=tau(factors[i]);if(12%d)throw Error("incompatible local divisors");let r=12/d;if(r===1)continue;while(!prime(fresh))fresh++;let p=fresh++,e=r-1;factors[i].set(p,e);conditions.push([p,e+1,mod(BigInt(p)**BigInt(e)-BigInt(J[i]),BigInt(p)**BigInt(e+1))]);pad.push([J[i],p,e]);}
let c=0n,L=1n;for(let [p,e,r] of conditions){let m=BigInt(p)**BigInt(e);let [g,s]=eg(L,m);if(g!==1n)throw Error("CRT gcd");c+=L*mod((r-c)*s,m);L*=m;c=mod(c,L)}
if(c<=7n)c+=L;
let C=factors.map(F=>[...F].reduce((z,[p,e])=>z*BigInt(p)**BigInt(e),1n));
let forms=C.map((D,i)=>{let b=2n*(c+BigInt(J[i]));if(2n*L%D||b%D)throw Error("nonintegral form");return [2n*L/D,b/D]});
let valuationChecks=0,identityChecks=0,primitiveChecks=0,localChecks=0,primeRootChecks=0,maxRoots=0;
for(let i=0;i<J.length;i++){if(tau(factors[i])!==12||gcd(...forms[i])!==1n)throw Error("cofactor/primitive");primitiveChecks++;for(let t=0n;t<=50n;t++){let n=2n*(L*t+c+BigInt(J[i])),f=forms[i][0]*t+forms[i][1];if(n!==C[i]*f||gcd(f,L)!==1n)throw Error("identity or coprimality");identityChecks++;for(let [p] of conditions){if(vp(n,BigInt(p))!==(factors[i].get(p)||0))throw Error("valuation drift");valuationChecks++;}}}
for(let p=2;p<=997;p++)if(prime(p)){let roots=0;for(let t=0;t<p;t++){if(forms.some(([a,b])=>mod(a*BigInt(t)+b,BigInt(p))===0n))roots++;localChecks++}if(roots>=p)throw Error("local obstruction");if(L%BigInt(p)===0n&&roots!==0)throw Error("fixed prime root");if(L%BigInt(p)!==0n&&roots!==15)throw Error("unexpected distinctness");maxRoots=Math.max(maxRoots,roots);primeRootChecks++;}
let startResidues=0;for(let r=0;r<16;r++){let ok=Array.from({length:15},(_,i)=>(r+i)%16).every(x=>x!==8);if(ok!==(r===9))throw Error("start residue");startResidues++;}
let bad=2n*((1n<<22n)-4n);if(vp(bad,2n)!==3||vp(bad,3n)!==1||vp(bad,11n)!==1||24%16===0)throw Error("v23 exclusion");
let exponents=[];for(let e=5;e<=24;e++)if(24%(e+1)===0)exponents.push(e);if(exponents.join(",")!=="5,7,11,23")throw Error("center exponents");
let generalChecks=0;for(let d=2;d<=100;d++){let h=2;while(d%h===0)h++;let gap=2**Math.min(h-1,12);if(h<=13)for(let start=0;start<gap;start++){let r=mod((gap>>1)-start,gap);if(r<0||r>=gap||((start+r)%gap)!==(gap>>1))throw Error("gap");generalChecks++;}}
let smallPair=0,tableCount=0;const limit=100001;let full=new Uint8Array(limit+1);for(let a=1;a**3<=limit;a++)for(let b=1;a**3*b**4<=limit;b++)for(let d=1;a**3*b**4*d**5<=limit;d++)full[a**3*b**4*d**5]=1;for(let n=1;n<=limit;n++){tableCount+=full[n];if(n<limit&&full[n]&&full[n+1])smallPair++}if(smallPair!==0||tableCount!==129)throw Error("cubefull check");
let neg=false;for(let [p,e,r] of conditions){if(p>=17){let i=pad.findIndex(x=>x[1]===p);let j=pad[i][0];let q=BigInt(p);let z=c;let shifted=z+mod(-z-BigInt(j),q**BigInt(e));if(vp(shifted+BigInt(j),q)>=e)neg=true;break}}if(!neg)throw Error("negative control");
return {fixedPrimes:conditions.length,forms:forms.length,L:L.toString(),c:c.toString(),conditions:conditions.map(([p,e,r])=>[p,e,r.toString()]),pad,C:C.map(String),linearForms:forms.map(a=>a.map(String)),valuationChecks,identityChecks,primitiveChecks,localChecks,primeRootChecks,maxRoots,startResidues,centerExponents:exponents,excludedCenterWitness:bad.toString(),generalChecks,smallCubefullCount:tableCount,smallPair,negativeControls:1};
}
console.log(JSON.stringify(audit(),null,2));
