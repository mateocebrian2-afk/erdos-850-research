import csv,math,collections,sys
R=list(csv.DictReader(open('Round13_54.csv')))
for t in map(int,sys.argv[1:]):
 qs=collections.Counter();out=[]
 for r in R:
  u,M,A,z,S=map(int,(r['u'],r['M'],r['A'],r['z'],r['S']))
  assert M%t==0
  n=M//t;Ap=math.gcd(A,n);rr=n//Ap;zp=S*pow(A//Ap,-1,rr)%rr if rr>1 else 0
  Sp=next(s for s in range(zp,n,rr)if math.gcd(Ap,s)==1)
  qs[u,n,Ap,zp,Sp]+=1
  out.append((u,M,A,z,S,n,Ap,zp,Sp))
 with open(f'map_reduce{t}_54.csv','w')as f:
  w=csv.writer(f);w.writerow(['u','M','A','z','S','n','Ap','zp','Sp']);w.writerows(out)
 with open(f'task_reduce{t}_54.txt','w')as f:
  for (u,n,Ap,zp,Sp),ct in sorted(qs.items(),key=lambda kv:(-kv[1],kv[0][2],kv[0][0],kv[0][3])):
   f.write(f'{u} {n} {Ap} {zp} {Sp}\n')
 print(t,len(qs))
