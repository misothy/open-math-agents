function audit(){
const det=(a,b,c)=>(b-a)*(c*c-a*a)-(c-a)*(b*b-a*a);
let triples=0,ordered=0,negative=0,controls=0;
for(let a=0n;a<128n;a++)for(let b=a+1n;b<128n;b++)for(let c=b+1n;c<128n;c++){
 const d=det(a,b,c);if(d===0n||d!==(b-a)*(c-a)*(c-b))throw Error("determinant");triples++;
}
let seed=2942026;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
for(let i=0;i<10000;i++){let a=BigInt(rng(200001)-100000),b=BigInt(rng(200001)-100000),c=BigInt(rng(200001)-100000);let d=det(a,b,c);if(d!==(b-a)*(c-a)*(c-b)||((d===0n)!==(a===b||a===c||b===c)))throw Error("signed determinant");ordered++;if(a<0n||b<0n||c<0n)negative++}
for(let [a,b,c] of [[1n,1n,2n],[1n,2n,1n],[1n,2n,2n]]){if(det(a,b,c)!==0n)throw Error("repeated point control");controls++}
let lineChecks=0,maxima=[];for(let n=0;n<=32;n++){let points=Array.from({length:n},(_,i)=>[BigInt(i),BigInt(i*i)]);let max=n?1:0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){let [x,y]=points[a],[u,v]=points[b];let count=0;for(let [s,t] of points){if((u-x)*(t-y)===(v-y)*(s-x))count++;lineChecks++}max=Math.max(max,count)}if(max!==Math.min(n,2))throw Error("maximum");maxima.push(max)}
function factorial(n){let r=1n;for(let k=2n;k<=n;k++)r*=k;return r}
const fact=factorial(27n);let tailChecks=0;
for(let i=0;i<500;i++){let p=BigInt(1+rng(100)),q=BigInt(1+rng(100));let num=fact*q**27n,den=p**27n;let J=(4n*num+den-1n)/den;if(J<1n)J=1n;for(let j of [J,J+1n,2n*J,10n*J]){if(num*(j+1n)**2n>den*j**3n)throw Error("tail domination");tailChecks++}}
return {seed:2942026,triples,ordered,negative,controls,lineChecks,configurationSizes:maxima.length,tailChecks};
}
console.log(JSON.stringify(audit(),null,2));
