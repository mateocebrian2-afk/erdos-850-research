import re,pathlib,math,collections,csv,sys
D={l.split()[0] for l in open('round11_status54.txt')if l.split()[1]=='0'}
R=[]
for p in sorted(pathlib.Path('../stage51').glob('Round[0-9][0-9][0-9].lean')):
 if p.name not in D:
  s=''.join(re.findall(r'"([^"]*)"',p.read_text().split('theorem count')[0]))
  R += [(u,665280,A,S%(665280//A),S)for u,A,S,inv in (tuple(map(int,x.split(',')))for x in s.split(';')if x)]
for t in map(int,sys.argv[1:]):
 qs=collections.Counter();out=[]
 for u,M,A,z,S in R:
  assert M%t==0
  n=M//t;Ap=math.gcd(A,n);rr=n//Ap;zp=S*pow(A//Ap,-1,rr)%rr if rr>1 else 0
  Sp=next(s for s in range(zp,n,rr)if math.gcd(Ap,s)==1)
  qs[u,n,Ap,zp,Sp]+=1
  out.append((u,M,A,z,S,n,Ap,zp,Sp))
 with open(f'map11_reduce{t}_54.csv','w')as f:
  w=csv.writer(f);w.writerow(['u','M','A','z','S','n','Ap','zp','Sp']);w.writerows(out)
 with open(f'task11_reduce{t}_54.txt','w')as f:
  for (u,n,Ap,zp,Sp),ct in sorted(qs.items(),key=lambda kv:(-kv[1],kv[0][2],kv[0][0],kv[0][3])):
   f.write(f'{u} {n} {Ap} {zp} {Sp}\n')
 print(t,len(qs))
