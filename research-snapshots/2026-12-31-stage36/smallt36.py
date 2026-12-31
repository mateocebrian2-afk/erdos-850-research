"""Finite t certificates. No primality assumptions on large factors:
an exact modular order F of a residue modulo every prime divisor
forces that divisor > F, hence Q < F^5 excludes p^5."""
import sympy as S, math,json
X=S.Symbol('x')
B=10**8
limit=B**5
out=[]
def ordercert(v):
  ff=S.factorint(v-1,limit=1000000)
  fs=[]
  for f,e in ff.items():
    if f<10**8 and S.isprime(f): fs.extend([int(f)]*e)
  F=math.prod(fs)
  if F**5<=v:return None
  for a in range(2,100):
    g=pow(a,(v-1)//F,v)
    if pow(g,F,v)==1 and all(math.gcd((pow(g,F//r,v)-1)%v,v)==1 for r in set(fs)):
      return {'F':F,'g':g,'fs':fs}
  return None
for t in range(177,800,8):
 if math.gcd(t,9)!=1: continue
 n=t-9
 factors=[]
 for m in S.divisors(n):
    v=int(S.cyclotomic_poly(m,X).subs(X,3))
    if v>=limit:
      f=S.factorint(v,limit=100000)
      for q,e in f.items(): factors.append(int(q)**e)
    else: factors.append(v)
 factors=[z for v in factors for z in ([81516726600079249,21775844224805408923066692226998392022049] if v==1775095540159377171261799587686317173393286900372755361201 else ([138424618868737,3913786281514524929,153849834853910661121] if v==83350359523839668906738182616297831422162449953458433 else ([9537896093307601,4106523677041507922228794417,31199592961514012689] if v==1222013056734445031639004359345881909406582033187310692528836113 else [v])))]
 if math.prod(factors)!=3**n-1:raise Exception('identity')
 if any(math.gcd(a,b)>=B for i,a in enumerate(factors) for b in factors[i+1:]):raise Exception('gcd')
 cs=[]
 for v in factors:
    if v<limit: cs.append({'v':v})
    else:
      print('attempting order cert',t,len(str(v)),flush=True)
      cert=ordercert(v)
      if cert is None:
        print('FAIL',t,n,'digits',len(str(v)),v,flush=True)
        break
      cs.append({'v':v,**cert})
 else:
    out.append({'t':t,'cs':cs})
    print('PASS',t,n,'max digits',len(str(max(factors))), 'factors',len(factors),flush=True)
    open('smallt36.json','w').write(json.dumps(out))
    continue
 break
