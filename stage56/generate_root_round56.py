"""Recreate case lists from exact published source character strings."""
from pathlib import Path
import re,hashlib
root=Path(__file__).resolve().parent.parent
parts=[]
def add(group,n,refs):
  name=f'{group}CaseData56_{n:02d}'
  parts.append((group,name))
  out=['import Plans51','namespace Stage56','open Stage51','set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
  data=[]
  for ref in refs:
    source=root/f'stage51/{ref[5:]}.lean'
    text=source.read_text()
    expr=re.search(r'^def '+ref+r' : List Case := (.*?)\ntheorem',text,re.M|re.S).group(1).strip()
    out.append(f'def copy{ref} : List Case := {expr}')
    data.append('copy'+ref)
    manifest.append((group,source.stem,ref,hashlib.sha256(expr.encode()).hexdigest()))
  out.append(f'def {name} : List Case := '+ '++'.join(data))
  out.append('end Stage56')
  (root/f'stage56/{name}.lean').write_text('\n'.join(out)+'\n')
manifest=[]
for n,refs in re.findall(r'^def initialPart(\d+) : List Case := (.+)$',(root/'stage53/Initial53.lean').read_text(),re.M):
  add('Root',int(n),re.findall(r'casesRoot\d+',refs))
for p in sorted(root.glob('stage54/Alt11DirectPart*.lean')):
  n,refs=re.search(r'^def alt11DirectPart(\d+) : List Case := (.+)$',p.read_text(),re.M).groups()
  add('Round',int(n),re.findall(r'casesRound\d+',refs))
out=[*(f'import {n}' for g,n in parts),'import RoundBridge56','import RootCoverage51','namespace Stage56','open Stage51 Stage52 Stage54 Stage55',
 'set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
for group,count in [('Root',24112),('Round',40437)]:
  out.append(f'def {group}Cases56 : List Case := '+'++'.join(n for g,n in parts if g==group))
  out.append(f'theorem {group}DataCount56 : {group}Cases56.length={count} := by native_decide')
out+=['end Stage56','#print axioms Stage56.RootDataCount56','#print axioms Stage56.RoundDataCount56']
(root/'stage56/RootRoundData56.lean').write_text('\n'.join(out)+'\n')
(root/'stage56/root_round_chunks56.txt').write_text('\n'.join(n for _,n in parts)+'\n')
(root/'stage56/root_round_rows56.tsv').write_text('scope\tmodule\tdefinition\tcase_sha256\n'+'\n'.join('\t'.join(x) for x in manifest)+'\n')
print(len(manifest),len(parts))
