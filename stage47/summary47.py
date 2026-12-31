"""Audit the fixed-a branch coverage, direct searches and independent mask runs.
Does not replace the proof of local checks or the previous stage hypotheses.
"""
from pathlib import Path
from collections import Counter,defaultdict
from math import gcd
import csv
p=Path(__file__).parent

def rows(glob): return [r for f in p.glob(glob) for r in csv.DictReader(open(f))]
def basekey(r):return tuple(map(int,(r['u'],r['A'],r['z'],r['a'])))
def key(r):return tuple(map(int,(r['u'],r['a'],r['M'],r['A'],r['z'])))
base=rows('INPUT_FRONTIER46.csv'); R=rows('fixed_*.csv'); expected={(int(x['u']),int(x['A']),int(x['z']),a) for x in base for a in range(17,102,2) if gcd(int(x['A']),a)==1};assert len(expected)==len(R)==2100 and {basekey(x) for x in R}==expected
W=[r for r in R if r['result']=='WITNESS']; assert all(x['result'] in ('EXCLUDED','WITNESS') for x in R)
print('Fixed a=17..101:',Counter(x['result'] for x in R),'; witness a values:',Counter(int(x['a']) for x in W))
A=[17,19,23,29,31]; aff={}
for a in A:
 rr=rows('affine17_[0-3].csv') if a==17 else rows(f'affine_{a}.csv')
 if a==17:
  second={key(x):x for x in rows('affine17_retry*.csv')}
  rr=[second[key(x)] if x['result']=='LIMIT' and key(x) in second else x for x in rr]
 parents=[x for x in W if int(x['a'])==a]
 expected={(int(x['u']),a,8648640*a,int(x['A']),int(x['z'])+i*(8648640//int(x['A']))) for x in parents for i in range(a)}
 assert len(rr)==len(expected) and {key(x) for x in rr}==expected and all(x['result'] in ('EXCLUDED','WITNESS') for x in rr)
 if a!=31:assert all(x['result']=='EXCLUDED' for x in rr)
 for x in rr:aff[key(x)]=x
 print('Affine a',a,len(parents),'parents',len(rr),Counter(x['result'] for x in rr))
second=rows('check_*.csv');assert len(second)==1272 and {key(x) for x in second}=={k for k in aff if k[1]!=31} and all(x['result']=='EXCLUDED' for x in second)
print('Independent mask calculation agrees on all 1272 earlier affine children.')
tail=rows('tailmask31_*.csv'); links=defaultdict(list);bykey=dict(aff)
for x in tail:
 parent=(int(x['u']),31,int(x['parentM']),int(x['parentA']),int(x['parentz']));links[parent].append(key(x));bykey[key(x)]=x
for k,vs in links.items():
 assert k in bykey and bykey[k]['result']=='WITNESS';u,a,m,A,z=k;mult=vs[0][2]//m;r=m//A
 expected={(u,a,m*mult,A,z+i*r) for i in range(mult)}|{(u,a,m*mult,A*mult,mult*z%r)}
 assert set(vs)==expected and len(vs)==len(expected)
def openLeaves(k):
 if k in links:return [l for u in links[k] for l in openLeaves(u)]
 return [] if bykey[k]['result'] in ('EXCLUDED','CAP') else [k]
assert not [l for k,v in aff.items() if v['result']=='WITNESS' for l in openLeaves(k)]
print('Two a=31 witnesses further refined:',len(tail),Counter(x['result'] for x in tail),'; all terminal leaves excluded.')
print('Conditional conclusion: a>=37, 2^35=34359738368 divides E=t-u.')
