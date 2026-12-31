"""Generate small Lean audit modules from the exact published bundles.
Original rejection code is NOT copied or altered. Each data declaration is
recorded by hashes so a later exact source-link theorem can identify it.
"""
from pathlib import Path
import ast,re,math,hashlib
root=Path(__file__).resolve().parent.parent
groups=[('Alt11',sorted(root.glob('stage54/Alt11_[0-9][0-9][0-9].lean'))),
        ('Reduced13',sorted([*root.glob('stage54/Reduced0_[0-9][0-9][0-9].lean'),*root.glob('stage54/Reduced1_[0-9][0-9][0-9].lean')])),
        ('Direct13',sorted(root.glob('stage54/Round13Batch[0-9][0-9][0-9].lean')))]
manifest=[];partmods=[];binders={}
for group,files in groups:
  comptype='R13Bundle' if group=='Direct13' else 'ReducedBundle54'
  audit='direct13Audit56' if group=='Direct13' else 'reducedAudit56'
  chunks=[]
  for i in range(0,len(files),10):
    name=f'{group}Data56_{i//10:02d}'
    chunks.append(name);partmods.append(name)
    rows=[]
    for f in files[i:i+10]:
      s=f.read_text();spec=re.search(r'^def spec : Specs := (.+)$',s,re.M).group(1)
      case=re.search(r'^def cases : List Case := (.+)$',s,re.M).group(1)
      m=math.prod(k for k,_ in ast.literal_eval(spec))
      if group=='Direct13':
        assert m==8648640
        req=int(re.search(r'excludedDense raw (\d+) 128',s).group(1))
        rows.append(f'⟨{spec},{req},{case}⟩')
      else:
        period=int(re.search(r'^def bundle : ReducedBundle54 := ⟨(\d+),',s,re.M).group(1))
        assert period==m
        rows.append(f'⟨{period},{spec},{case}⟩')
      manifest.append((group,f.stem,m,hashlib.sha256(spec.encode()).hexdigest(),hashlib.sha256(case.encode()).hexdigest(),name,i%10+len(rows)-1))
    out=[f'import RoundBridge56','namespace Stage56','open Stage51 Stage52 Stage54 Stage55',
         'set_option maxHeartbeats 0','set_option maxRecDepth 1000000',
         f'def {name} : List {comptype} := [',',\n'.join(rows)+']',
         f'theorem {name}Audit : {name}.all {audit}=true := by native_decide',
         'end Stage56',f'#print axioms Stage56.{name}Audit']
    (root/f'stage56/{name}.lean').write_text('\n'.join(out)+'\n')
  binders[group]=chunks
out=[*(f'import {n}' for n in partmods),'namespace Stage56','open Stage51 Stage52 Stage54 Stage55','set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
for group,ch in binders.items():
  comptype='R13Bundle' if group=='Direct13' else 'ReducedBundle54'
  audit='direct13Audit56' if group=='Direct13' else 'reducedAudit56'
  field='direct13Compatible56' if group=='Direct13' else 'reducedCompatible56'
  label='round13Chart c' if group=='Direct13' else 'reducedChart54 b c'
  comp='R13Compatible b c' if group=='Direct13' else 'ReducedCompatible54 b.spec c'
  out += [f'def {group}Bundles56 : List {comptype} := '+ '++'.join(ch),
          f'theorem {group}Audit56 : {group}Bundles56.all {audit}=true := by',
          f'  simp only [{group}Bundles56,List.all_append,'+','.join(n+'Audit' for n in ch)+',Bool.and_self]',
          f'theorem {group}Compatibility56 (s : Input55) (b : {comptype}) (hb : b∈{group}Bundles56)',
          f'    (c : Case) (hc : c∈b.cases) (h : Normalized54 s.B s.D s.u ({label})) : {comp} :=',
          f'  {field} s b c hc (List.all_eq_true.mp {group}Audit56 b hb) h']
out+=['end Stage56',*[f'#print axioms Stage56.{g}Compatibility56' for g in binders]]
(root/'stage56/RoundData56.lean').write_text('\n'.join(out)+'\n')
(root/'stage56/round_chunks56.txt').write_text('\n'.join(partmods)+'\n')
(root/'stage56/round_rows56.tsv').write_text('scope\tmodule\tperiod\tspec_sha256\tcase_sha256\tchunk\tindex\n'+'\n'.join('\t'.join(map(str,x)) for x in manifest)+'\n')
print(len(manifest),len(partmods))
