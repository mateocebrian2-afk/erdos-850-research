from pathlib import Path
from math import gcd
import csv,glob
D=Path(__file__).parent
P=[tuple(map(int,l.split())) for l in open('../stage50/new17parents.txt')]
PC={}
for f in D.glob('collectfull_*.log'):
 for line in open(f):
  if line.startswith('PAIR '):
   u,m,A,z,S,j,e=map(int,line.split()[1:]);PC.setdefault((u,m,A,z),[]).append((j,e))
rs=list(csv.reader(open('digitcert51.csv')));assert len(rs)==234
def children(p):
 u,m,A,z=p;k=17;r=m//A
 return [(u,m*k,A,z+i*r)for i in range(k)]+[(u,m*k,A*k,k*z%r)]
def rep(m,A,z):return next(s for s in range(z,m,m//A)if gcd(s,A)==1)
def eg(a,b):
 if not b:return(a,1,0)
 g,x,y=eg(b,a%b);return(g,y,x-a//b*y)
total=invalid=local=0
for i,p in enumerate(P):
 u,m,A,z=p;S=rep(m,A,z)
 rr=rs[i*18:(i+1)*18];assert len(rr)==18
 texts=[]
 for q,r in zip(children(p),rr):
  _,M,B,w=q;S2=rep(M,B,w);_,x,y=eg(A,S)
  lam=(x*B+y*S2)%m
  assert tuple(map(int,r[:8]))==(i,u,A,z,B,w,S2,lam)
  inval,loc=map(int,r[8:10]);txt=r[10]
  assert len(txt)==2*289*len(PC[p]) and inval+loc==len(txt)//2
  nums=[int(txt[j:j+2],16)for j in range(0,len(txt),2)]
  assert nums.count(0)==inval and max(nums)<=127
  total+=len(nums);invalid+=inval;local+=loc
  texts.append(' ++ '.join('"'+txt[j:j+1000]+'"' for j in range(0,len(txt),1000)))
 with open(D/f'DigitProof{i:02}.lean','w')as f:
  f.write('import ParentData51\nimport DigitCert51\nnamespace Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  f.write(f'def certs{i:02} : List String := [\n'+',\n'.join(texts)+']\n')
  f.write(f'theorem digitCount{i:02} : certs{i:02}.length=18 := by native_decide\n')
  f.write(f'theorem digitProof{i:02} : (lifts{i:02}.zip certs{i:02}).all (fun (d,s) => verifyDigitCert d.1 d.2 s)=true := by native_decide\n')
  f.write(f'#print axioms digitProof{i:02}\nend Stage51\n')
print('Digit rows:',total,'elementary rejections:',invalid,'one-prime obstructions:',local)
