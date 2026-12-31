import csv,collections,sys
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
R=list(csv.DictReader(open('Round13_54.csv')));D={l.split()[0].removesuffix('.lean')for l in open('round13_status54.txt')if l.split()[1]=='0'}
allcovered={K(r) for r in R if r['batch']in D}
for t in [72,48,36,24,12,6,3,2]:
 files=[f'reduce{t}_54.csv'] if t not in [6,3,2] else (['reduce6pilot54.csv','reduce6remaining54.csv']if t==6 else [f'reduce{t}remaining54.csv'])
 ex=set()
 for f in files:
  try:ex|={K(r)for r in csv.DictReader(open(f))if r['result']=='EXCLUDED'}
  except FileNotFoundError:pass
 covered={K(r)for r in csv.DictReader(open(f'map_reduce{t}_54.csv'))if tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'])))in ex}
 allcovered|=covered
todo={K(r)for r in R}-allcovered
t=int(sys.argv[1])
pairs={tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'],r['Sp'])))for r in csv.DictReader(open(f'map_reduce{t}_54.csv'))if K(r)in todo}
with open(f'task_remaining{t}_54.txt','w')as f:
 for q in sorted(pairs):f.write(' '.join(map(str,q))+'\n')
print(t,len(pairs),'uncovered original',len(todo))
