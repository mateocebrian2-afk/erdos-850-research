from pathlib import Path
import csv,sympy as s
from math import gcd,log,exp,prod
D=Path('.')
M=8648640;A=665280;u=7;S=59
small=[d+1 for d in s.divisors(M)if d>=4 and d+1<=100000 and s.isprime(d+1)]
large=[d+1 for d in s.divisors(M)if d>=4 and d+1>100000 and s.isprime(d+1)]
new=[d+1 for d in s.divisors(M*17)if d>=4 and M%d!=0 and s.isprime(d+1)]
gen={l:int(s.primitive_root(l))for l in small+large+new}
ds=s.divisors(M);cost={1:0};pred={};fs=list(s.factorint(M))
for m in ds[1:]:
 w=2*log(m)-log(gcd(m,64))
 for l in small:
  if m%(l-1)==0:
   n=(l-1)//gcd(A,l-1);w+=log(1-1/l if n==1 else 1-(1-1/n)**n)
 width=exp(w);opts=[]
 for k in fs:
  if m%k==0:
   n=m//k;work=1+sum(.025*min(20,(l-1)//gcd(A,l-1))for l in small if m%(l-1)==0 and n%(l-1)!=0)
   opts.append((cost[n]+width*work,n))
 cost[m],pred[m]=min(opts)
m=M;steps=[]
while m>1:steps.append(m//pred[m]);m=pred[m]
steps.reverse();p=1;plan=[]
for k in steps:
 n=p*k
 ls=sorted((l for l in small if n%(l-1)==0 and p%(l-1)!=0),key=lambda l:((l-1)//gcd(A,l-1)==1,(l-1)//gcd(A,l-1),l))
 plan.append((k,[(l,gen[l])for l in ls]));p=n
pp=[tuple(map(int,l.split()[-2:]))for l in open('special52parent.log')if l.startswith('PAIR ')]
assert len(pp)==2
R=list(csv.reader(open('special52digits.csv')));assert len(R)==18
def le(xs):return '['+','.join(str(x).replace(' ','')for x in xs)+']'
with open('Special52.lean','w')as f:
 f.write('import DigitCert51\nnamespace Stage52\nopen Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def ps : Specs := ['+','.join('('+str(k)+','+le(ls)+')'for k,ls in plan)+']\n')
 f.write('def large : List (Nat × Nat) := '+le([(l,gen[l])for l in large])+'\n')
 f.write('def parent : Case := ⟨7,665280,59,'+str(pow(59,-1,665280))+'⟩\n')
 f.write('def pairs : List (Nat × Nat) := '+le(pp)+'\n')
 for B in sorted({int(r[4])for r in R}):
  ls=sorted(new,key=lambda l:((l-1)//gcd(B,l-1),l))
  f.write(f'def tests{B} : List (Nat × Nat) := '+le([(l,gen[l])for l in ls])+'\n')
 vals=[];texts=[]
 for r in R:
  _,u,A,z,B,w,S2,lam,invalid,local=map(int,r[:10]);txt=r[10];assert len(txt)==2*289*len(pp)
  vals.append(f'(tests{B},⟨⟨{u},{B},{S2},{pow(S2,-1,B)}⟩,{A},59,8648640,17,{lam},pairs⟩)')
  texts.append(' ++ '.join('"'+txt[j:j+1000]+'"'for j in range(0,len(txt),1000)))
 f.write('def lifts : List (List (Nat × Nat) × Lift) := [\n'+',\n'.join(vals)+']\n')
 f.write('def certs : List String := [\n'+',\n'.join(texts)+']\n')
 f.write('theorem fieldsOK : (makeFields ps).all (fun (_,ls) => ls.all fieldOK)=true := by native_decide\n')
 f.write('theorem parentOK : samePairs (parentPairs (makeFields ps) large parent) pairs=true := by native_decide\n')
 f.write('theorem allLifts : (lifts.zip certs).all (fun (t,s) => verifyDigitCert t.1 t.2 s)=true := by native_decide\n')
 f.write('#print axioms fieldsOK\n#print axioms parentOK\n#print axioms allLifts\nend Stage52\n')
