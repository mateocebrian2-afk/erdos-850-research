"""Isolated data-only reconstruction of original declarations.

No theorem is copied, assumed, or replaced. Each declaration is copied
verbatim with its original namespace; compile the snapshot in its own
directory only for exact-equality checking. Do not import this together
with the real original modules that declare the same names.
"""
from pathlib import Path
import re,hashlib,collections
root=Path(__file__).resolve().parent.parent; dest=root/'stage56'/'snapshot'
dest.mkdir(exist_ok=True)
parts=[]; manifest=[]

def defblocks(p, wanted=None):
    text=p.read_text()
    out=[]
    for m in re.finditer(r'^def (\w+)\b',text,re.M):
        name=m.group(1)
        if wanted is not None and name not in wanted:continue
        tail=text[m.start():]
        after=re.search(r'\n(?=(?:def |theorem |#print |end |namespace |/--))',tail)
        body=tail[:after.start()].strip() if after else tail.strip()
        out.append(body)
        manifest.append((str(p.relative_to(root)),name,hashlib.sha256(body.encode()).hexdigest()))
    return out

def write_chunk(name,imp,entries):
    parts.append(name)
    out=[*(f'import {x}' for x in imp),'set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
    for ns,p,wanted in entries:
        out.append('namespace '+ns);out.append('open Stage51 Stage52' if ns!='Stage51' else 'open Stage51')
        out.extend(defblocks(p,wanted));out.append('end '+ns)
    (dest/(name+'.lean')).write_text('\n'.join(out)+'\n')

# 163 direct-case data declarations (identical original names).
sheet=collections.defaultdict(list)
for row in (root/'stage56/root_round_rows56.tsv').read_text().splitlines()[1:]:
    scope,mod,ref,_=row.split('\t');sheet[scope].append((mod,ref))
for scope,rows in sheet.items():
    for i in range(0,len(rows),10):
        write_chunk(f'Orig{scope}56_{i//10:02d}',['Plans51'],[('Stage51',root/f'stage51/{mod}.lean',{ref}) for mod,ref in rows[i:i+10]])

# 216 exact bundle declarations. No certificate-check theorem is imported.
sheet=collections.defaultdict(list)
for row in (root/'stage56/round_rows56.tsv').read_text().splitlines()[1:]:
    group,mod,_,_,_,chunk,_=row.split('\t');sheet[chunk].append(mod)
for i,(chunk,mods) in enumerate(sheet.items()):
    write_chunk(f'OrigBundle56_{i:02d}',['ReducedCore54','Round13Core54'],[('Stage54.'+mod,root/f'stage54/{mod}.lean',{'spec','raw','cases','bundle'}) for mod in mods])

# 277 scope modules not already imported by the freshly rebuilt 17 scope.
mods=[]
for row in (root/'stage56/scope_rows56.tsv').read_text().splitlines()[1:]:
    scope,_,mod,*_=row.split('\t')
    if scope!='17':mods.append(mod)
assert len(set(mods))==277
for i in range(0,len(mods),10):
    write_chunk(f'OrigScope56_{i//10:02d}',['Hybrid52'],[('Stage53.'+mod,root/f'stage53/{mod}.lean',{'spec0','raw0','c0'}) for mod in mods[i:i+10]])

out=[*(f'import {n}' for n in parts),'import Scope53','import Scope29_53','import ReducedCore54','import Round13Core54',
     'set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
def aggregate(ns,p,wanted):
    out.append('namespace '+ns);out.append('open Stage51 Stage52')
    out.extend(defblocks(p,wanted));out.append('end '+ns)
aggregate('Stage53',root/'stage53/Initial53.lean',{f'initialPart{i}' for i in range(7)}|{'initialCases53'})
for p in sorted(root.glob('stage54/Alt11DirectPart*.lean')):
    aggregate('Stage54',p,{p.stem[0].lower()+p.stem[1:]})
aggregate('Stage54',root/'stage54/Direct11_54.lean',{'direct11Cases'})
for p in sorted(root.glob('stage54/Alt11Part*_54.lean')):
    n=re.search(r'Alt11Part(\d+)',p.stem).group(1);aggregate('Stage54',p,{'alt11Part'+n})
for p in sorted(root.glob('stage54/ReducedPart*_54.lean')):
    n=re.search(r'ReducedPart(\d+)',p.stem).group(1);aggregate('Stage54',p,{'reducedPart'+n})
aggregate('Stage54',root/'stage54/Combined11_54.lean',{'reducedBundles11'})
aggregate('Stage54',root/'stage54/Combined13_54.lean',{'reducedBundles13'})
aggregate('Stage54',root/'stage54/Direct13_54.lean',{'direct13Bundles'})
for k in (19,23):aggregate('Stage53',root/f'stage53/Certified{k}_53.lean',{f'entries{k}'})
for k in range(5):aggregate('Stage53',root/f'stage53/Certified29Part{k}.lean',{f'entries29Part{k}'})
aggregate('Stage53',root/'stage53/Certified29_53.lean',{'entries29'})
(dest/'OriginalSnapshot56.lean').write_text('\n'.join(out)+'\n')
(dest/'snapshot_chunks56.txt').write_text('\n'.join(parts)+'\n')
(root/'stage56/original_snapshot56.tsv').write_text('source\tdeclaration\tsha256\n'+'\n'.join('\t'.join(x) for x in manifest)+'\n')
print(len(parts),'data-only modules',len(manifest),'copied declarations')
