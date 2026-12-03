function linearExtension(M){
 const {q,calc,same,parse,fmt,plain,custom}=M;
 const abs=a=>q(Math.abs(a.n),a.d,a.k),neg=a=>q(-a.n,a.d,a.k),zero=()=>q(0),one=()=>q(1),term=(c,x=false)=>({c,x}),group=(c,terms)=>({c,terms});
 const par=s=>'<span class="paren">('+s+')</span>';
 function coefficients(ts){let a=zero(),b=zero();for(const t of ts){if(t.terms){const z=coefficients(t.terms);a=calc(a,'+',calc(t.c,'*',z.a));b=calc(b,'+',calc(t.c,'*',z.b))}else if(t.x)a=calc(a,'+',t.c);else b=calc(b,'+',t.c)}return {a,b}}
 const hasVar=ts=>ts.some(t=>t.x||t.terms&&hasVar(t.terms));
 const scale=(t,c)=>({...t,c:calc(t.c,'*',c)});
 const scaled=(ts,c)=>ts.length===1?[scale(ts[0],c)]:[group(c,ts)];
 function renderTerm(t,subsequent=false){
   const c=t.c,n=abs(c),sign=c.n<0?'−':subsequent?'+':'',prefix=sign?(subsequent?' '+sign+' ':sign):'';
   if(t.terms||t.x){const k=n.n===n.d?'':n.k==='m'&&n.d!==1?par(fmt(n)):fmt(n);return prefix+k+(t.terms?par(renderSide(t.terms)):M.expr([]))}
   return prefix+fmt(n)
 }
 function renderSide(ts,focus=''){return ts.length?ts.map((t,i)=>{const s=renderTerm(t,i>0);return (focus==='distribute'&&t.terms||focus==='combine'&&!t.terms&&ts.filter(z=>!z.terms&&!!z.x===!!t.x).length>1)?'<span class="simplify-mark">'+s+'</span>':s}).join(''):'0'}
 function simplifySide(ts,action){
   if(action==='distribute'){if(!ts.some(t=>t.terms))return null;return ts.flatMap(t=>t.terms?t.terms.map(z=>scale(z,t.c)):[t])}
   if(![false,true].some(k=>ts.filter(t=>!t.terms&&!!t.x===k).length>1))return null;
   let out=[],seen=new Set();for(const t of ts){if(t.terms){out.push(t);continue}const k=!!t.x;if(seen.has(k))continue;seen.add(k);const c=ts.filter(z=>!z.terms&&!!z.x===k).reduce((v,z)=>calc(v,'+',z.c),zero());if(c.n!==0)out.push(term(c,k))}return out.length?out:[term(zero())]
 }
 function generalPlan(g){for(const side of ['L','R'])if(g[side].some(t=>t.terms))return {side,action:'distribute'};for(const side of ['L','R'])if(simplifySide(g[side],'combine'))return {side,action:'combine'};return {delta:neg(coefficients(g.R).a)}}
 function addVariable(ts,delta){let out=ts.map(t=>({...t})),i=out.findIndex(t=>t.x&&!t.terms);if(i<0)out.unshift(term(delta,true));else{out[i].c=calc(out[i].c,'+',delta);if(!out[i].c.n)out.splice(i,1)}return out.length?out:[term(zero())]}
 function toLegacy(g){if(['L','R'].some(s=>g[s].some(t=>t.terms)||simplifySide(g[s],'combine')))return null;let L=coefficients(g.L),R=coefficients(g.R);if(R.a.n!==0)return null;if(!L.a.n)throw Error('Equation does not have a unique solution.');let ls=[];if(!same(L.a,one()))ls.push({o:'*',v:L.a});if(L.b.n)ls.push({o:L.b.n<0?'-':'+',v:abs(L.b)});return {ls,r:R.b}}
 function parseTerm(s,v){s=s.trim();if(s.endsWith(v)){let a=s.slice(0,-1).trim();if(a===''||a==='+')a='1';if(a==='-'||a==='−')a='-1';const c=parse(a);return c?{c,x:true}:null}const c=parse(s);return c?{c,x:false}:null}
 function parseGeneral(input){
   const err=m=>{throw Error(m)},source=input.trim().replace(/[−–]/g,'-').replace(/[×·]/g,'*').replace(/÷/g,'/').replace(/\u00a0/g,' '),sides=source.split('=');
   if(source.length>120||sides.length!==2||sides.some(s=>!s.trim()))err('Enter one linear equation with an equals sign.');
   let v=null;
   function read(s){
     let tokens=[],pos=0;while(pos<s.length){if(/\s/.test(s[pos])){pos++;continue}let m=s.slice(pos).match(/^\d+\s+\d+\/\d+/)||s.slice(pos).match(/^(?:\d+(?:\.\d+)?|\.\d+)/);if(m){let c=parse(m[0]);if(!c)err('Invalid number.');tokens.push({t:'n',c});pos+=m[0].length;continue}let c=s[pos++];if(/[a-zA-Z]/.test(c)){if(v&&v!==c)err('Use only one variable letter.');v=c;tokens.push({t:'x'})}else if('+-*/()'.includes(c))tokens.push({t:c});else err('Use numbers, parentheses and +, −, ×, ÷.')}
     let i=0;const peek=()=>tokens[i]?.t,take=()=>tokens[i++];
     function atom(){let t=take();if(!t)err('Incomplete expression.');if(t.t==='n')return [term(t.c)];if(t.t==='x')return [term(one(),true)];if(t.t==='('){let a=sum();if(peek()!==')')err('Check parentheses.');take();return a}if(t.t==='+')return atom();if(t.t==='-')return atom().map(z=>scale(z,q(-1)));err('Check the expression.')}
     function product(){let a=atom();while(['*','/','x','('].includes(peek())){let o=peek();if(o==='*'||o==='/')take();else o='*';let b=atom();if(o==='/'){if(hasVar(b))err('Variables in denominators are not supported.');let d=coefficients(b).b;if(!d.n)err('Division by zero.');let c=calc(one(),'/',d);if(c.d!==1&&c.k==='i')c=q(c.n,c.d,'f');a=scaled(a,c)}else{if(hasVar(a)&&hasVar(b))err('Only linear equations are supported.');if(!hasVar(a)&&(hasVar(b)||a.length===1))a=scaled(b,coefficients(a).b);else a=scaled(a,coefficients(b).b)}}return a}
     function sum(){let a=product();while(peek()==='+'||peek()==='-'){let o=take().t,b=product();a=a.concat(o==='-'?b.map(z=>scale(z,q(-1))):b)}return a}
     let a=sum();if(i!==tokens.length)err('Check the expression.');return a
   }
   let L=read(sides[0]),R=read(sides[1]);if(!v)err('Include a variable.');const l=coefficients(L),r=coefficients(R),d=calc(l.a,'-',r.a);if(!d.n)err('Use an equation with exactly one solution.');const solution=calc(calc(r.b,'-',l.b),'/',d);
   return {general:{L,R},solution,variable:v}
 }
 function customAny(s){
   let simple=null;try{simple=custom(s)}catch{}
   const p=parseGeneral(s),g=p.general;
   if(simple&&!g.L.some(t=>t.terms)&&!g.R.some(t=>t.terms)&&!simplifySide(g.L,'combine')&&!simplifySide(g.R,'combine'))return simple;
   return p
 }
 const pick=a=>a[Math.floor(Math.random()*a.length)],rand=(a,b)=>a+Math.floor(Math.random()*(b-a+1));
 function practice(cfg){
   const p=M.generate(cfg),n=p.ls.length;
   if(!cfg.complex||n<2||Math.random()<.45)return p;
   const canMult=cfg.ops.includes('*'),canAdd=cfg.ops.includes('+')||cfg.ops.includes('-');
   if(!canAdd)return p;
   const c=()=>{const k=pick(cfg.types);let v=k==='i'?q(rand(2,cfg.max)):k==='d'?q(rand(2,9),10,'d'):k==='f'?q(rand(1,4),5,'f'):q(rand(5,11),4,'m');return cfg.neg&&Math.random()<.3?neg(v):v};
   const s=p.solution,make=()=>{let a=c(),b=c();if(!cfg.ops.includes('+'))b=neg(abs(b));return canMult&&Math.random()<.75?[group(a,[term(one(),true),term(b)])]:[term(a,true),term(b)]};
   let L=make(),R=n>=3?make():[term(c())];if(n>=3||!canMult)L.push(term(c(),true));else L.push(term(c()));
   if(n>=3)R.push(term(c(),Math.random()<.6));
   let l=coefficients(L),r=coefficients(R);if(same(l.a,r.a)){L.push(term(one(),true));l=coefficients(L)}
   const adjust=calc(calc(calc(l.a,'*',s),'+',l.b),'-',calc(calc(r.a,'*',s),'+',r.b));if(adjust.n)R.push(term(adjust));
   return {general:{L,R},solution:s,variable:'x'}
 }
 return Object.assign(M,{customAny,practice,renderSide,renderTerm,simplifySide,coefficients,toLegacy,generalPlan,addVariable,parseTerm,neg,abs})
}