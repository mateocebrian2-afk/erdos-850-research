from pathlib import Path
import csv,glob,collections
D=Path(__file__).parent
rows=[r for f in D.glob('../stage50/aff_*.csv')for r in csv.DictReader(open(f))]
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
orig={K(r):r for r in rows};assert len(orig)==1146
cand={};sets=collections.defaultdict(set)
for mp in D.glob('map_*.csv'):
 tag=mp.stem.split('_')[1]
 rs={K(r):r for f in D.glob(f'res_{tag}_*.csv')for r in csv.DictReader(open(f)) if r['result']=='EXCLUDED'}
 for r in csv.DictReader(open(mp)):
  q=tuple(int(r[k])for k in ('u','n','Ap','zp'));p=tuple(int(r[k])for k in ('u','M','A','z'))
  if q in rs:
   cand[q]=rs[q];sets[q].add(p)
covered=set().union(*sets.values());print('reduced coverage',len(covered),'of',len(orig),'candidate reductions',len(cand))
for p,r in orig.items():
 if p not in covered:cand[p]=r;sets[p].add(p)
U=set(orig);chosen=[];assigned={}
while U:
 q=max(sets,key=lambda q:(len(sets[q]&U)/(int(cand[q]['nodes'])+100000),len(sets[q]&U),-int(cand[q]['nodes'])))
 new=sets[q]&U;assert new
 chosen.append((q,len(new),int(cand[q]['nodes'])))
 for p in new:assigned[p]=q
 U-=new
print('chosen',len(chosen),'total searches',sum(n for _,_,n in chosen),'first ten:',chosen[:10])
with open('grouped52.csv','w')as f:
 w=csv.writer(f);w.writerow(['u','M','A','z','S','n','Ap','zp','Sp','nodes'])
 for p,q in sorted(assigned.items()):
  w.writerow((*p,int(orig[p]['S']),*q[1:],int(cand[q]['S']),int(cand[q]['nodes'])))
with open('groups52.csv','w')as f:
 w=csv.writer(f);w.writerow(['u','M','A','z','S','coverage','nodes'])
 for q,n,work in chosen:w.writerow((*q,int(cand[q]['S']),n,work))
print('first 24 cover',sum(n for _,n,_ in chosen[:24]),'first48',sum(n for _,n,_ in chosen[:48]))
