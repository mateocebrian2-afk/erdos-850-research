"""Attest the exact original structural objects to the same checked source."""
from pathlib import Path
import hashlib,json,tarfile,sys
ROOT=Path(__file__).resolve().parent.parent;SRC=ROOT/'Residuo15_850';OUT=SRC/'.lake/build/lib/lean'
seen=set()
def visit(m):
 if m in seen:return
 p=SRC/(m.replace('.','/')+'.lean')
 if not p.exists():return
 seen.add(m)
 for l in p.read_text().splitlines():
  if l.startswith('import '):
   for j in l.split()[1:]:visit(j)
visit('Descenso850')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
dest=ROOT/'stage57/artifacts';dest.mkdir(exist_ok=True)
if sys.argv[1]=='pack':
 rows=[]
 for m in sorted(seen):
  p=SRC/(m.replace('.','/')+'.lean');o=OUT/(m.replace('.','/')+'.olean')
  assert o.exists(),m
  rows.append({'module':m,'source':str(p.relative_to(ROOT)),'source_sha256':sha(p),'object':str(o.relative_to(ROOT)),'object_sha256':sha(o)})
 manifest=dest/'structure.json';manifest.write_text(json.dumps(rows,indent=2))
 with tarfile.open(dest/'structure.tar.gz','w:gz') as tar:
  tar.add(manifest,arcname='stage57/manifests/structure.json')
  for row in rows:tar.add(ROOT/row['object'],arcname=row['object'])
 print('STRUCTURE VERIFIED',len(rows))
elif sys.argv[1]=='verify':
 rows=json.loads((ROOT/'stage57/manifests/structure.json').read_text())
 assert len(rows)==len(seen) and {r['module'] for r in rows}==seen
 for r in rows:
  p=SRC/(r['module'].replace('.','/')+'.lean');o=OUT/(r['module'].replace('.','/')+'.olean')
  assert str(p.relative_to(ROOT))==r['source'] and str(o.relative_to(ROOT))==r['object']
  assert sha(p)==r['source_sha256'] and sha(o)==r['object_sha256']
 print('STRUCTURE SOURCE/OBJECT IDENTITY VERIFIED',len(rows))
else:raise ValueError(sys.argv)
