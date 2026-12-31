from pathlib import Path
from functools import lru_cache
src=Path('../stage52/make_hybrid52.py').read_text().split('R=[r for t in (6,12)')[0]
exec(src.replace('D=Path(__file__).parent','D=Path(".")').replace('import Hybrid52','import Fast53').replace('excludedMemo raw','excludedFast raw').replace(' 64 c{i}',' 128 c{i}'))
plan=lru_cache(None)(plan)
G=read('../stage52/groups52.csv')
def out(name,r):
 write(name,[r])
 f=Path(name+'.lean');s=f.read_text().replace('namespace Stage52\nopen Stage51','namespace Stage53.'+name+'\nopen Stage51 Stage52').replace('end Stage52','end Stage53.'+name)
 f.write_text(s)
for i,r in enumerate([r for r in read('../stage52/grouped52.csv')if r['M']==r['n']]):
 out(f'NativeGrow{i:02d}',r)
for i,r in enumerate(G):
 if int(r['M'])!=147026880:out(f'NativeGroup{i:03d}',r)
