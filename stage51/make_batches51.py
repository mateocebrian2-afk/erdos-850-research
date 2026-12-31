from pathlib import Path
import csv,glob,sympy as s
D=Path(__file__).parent
def read(p):return list(csv.DictReader(open(p)))
def load(p):return [r for f in D.glob(p) for r in read(f)]
def make_plan(m,ks):
 assert __import__('math').prod(ks)==m
 ps=[d+1 for d in s.divisors(m) if d>=4 and s.isprime(d+1)]
 old=1;L=[]
 for k in ks:
  n=old*k
  ls=[(l,int(s.primitive_root(l))) for l in ps if n%(l-1)==0 and old%(l-1)!=0]
  L.append((k,ls));old=n
 return L
def le(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
p0=make_plan(60480,[8,2,3,7,3,5,3,2,2])
p11=make_plan(665280,[8,2,3,7,3,5,3,2,2,11])
with open(D/'Plans51.lean','w') as f:
 f.write('import Sieve51\nnamespace Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 for name,p in [('rootPlan',p0),('roundPlan',p11)]:
  pl='['+','.join(('('+str(k)+','+le(ls)+')') for k,ls in p)+']'
  f.write(f'def {name} : Specs := {pl}\n')
 f.write(r'''def parse (s : String) : List Case :=
  (s.splitOn ";").filterMap fun line =>
    match line.splitOn "," with
    | [u,A,S,i] => some ⟨u.toNat?.getD 0,A.toNat?.getD 0,S.toNat?.getD 0,i.toNat?.getD 0⟩
    | _ => none
theorem rootsFieldsOK : (makeFields rootPlan).all (fun (_,ls) => ls.all fieldOK)=true := by native_decide
theorem roundFieldsOK : (makeFields roundPlan).all (fun (_,ls) => ls.all fieldOK)=true := by native_decide
#print axioms rootsFieldsOK
#print axioms roundFieldsOK
end Stage51
''')
def rows(stage):
 rs=load('../stage50/'+stage+'_*.csv');rs=[r for r in rs if r['result']=='EXCLUDED']
 return sorted(rs,key=lambda r:(int(r['A']),int(r['u']),int(r['z'])))
def encode(rs):
 return ';'.join(','.join(map(str,(int(r['u']),int(r['A']),int(r['S']),pow(int(r['S']),-1,int(r['A']))))) for r in rs)
def batchfile(name,rs,plan,req=8):
 st=encode(rs)
 # Split strings at case boundaries to limit individual literal size and ensure correct separators.
 chunks=[st[i:i+1000] for i in range(0,len(st),1000)]
 expr=' ++ '.join('"'+x+'"' for x in chunks)
 with open(D/(name+'.lean'),'w')as f:
  f.write(f'import Plans51\nnamespace Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\ndef cases{name} : List Case := parse ({expr})\n')
  f.write(f'theorem count{name} : cases{name}.length={len(rs)} := by native_decide\n')
  f.write(f'theorem check{name} : cases{name}.all (excluded (makeFields {plan}) {req})=true := by native_decide\n')
  f.write(f'#print axioms check{name}\nend Stage51\n')
root=rows('first');rounds=rows('round')
assert len(root)==24112 and len(rounds)==42037
batchfile('Sample',root[::240][:100],'rootPlan')
for i in range(0,len(root),400):batchfile(f'Root{i//400:02}',root[i:i+400],'rootPlan')
for i in range(0,len(rounds),400):batchfile(f'Round{i//400:03}',rounds[i:i+400],'roundPlan')
print('root cases',len(root),'round cases',len(rounds),'root batches', (len(root)+399)//400)
