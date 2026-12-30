"""Generate candidate certificates. Their validity is checked independently
by exact rational arithmetic, and by Lean."""
from probe33 import *
slabs=[(30,35,2048),(35,40,2048),(40,50,2048),(50,60,2048),(60,80,1024),(80,100,1024),(100,120,1024),(120,150,1024),(150,180,1024),(180,220,1024)]
M=20
out=[]
for low,high,mesh in slabs:
 s,lam,powers,CY,CT,gaps=cert(low/1000,high/1000,M,mesh)
 assert max(gaps)<-.00005,(low,high,max(gaps))
 out.append((s,lam,powers,CY,CT))
def vec(xs):return '!['+','.join(str(int(x)) for x in xs)+']'
with open('Data33.lean','w') as f:
 f.write('import Cheb32\nimport Budget32\nnamespace Cubic850.N32.Corners33\n')
 f.write('def lowsI : Fin 10 → ℕ := '+vec([l for l,h,m in slabs])+'\n')
 f.write('def highsI : Fin 10 → ℕ := '+vec([h for l,h,m in slabs])+'\n')
 f.write('def meshes : Fin 10 → ℕ := '+vec([m for l,h,m in slabs])+'\n')
 f.write('def offsetsI : Fin 10 → Fin 7 → ℤ := ![\n'+',\n'.join(vec(s) for s,_,_,_,_ in out)+']\n')
 f.write('def slopesI : Fin 10 → Fin 7 → Fin 20 → ℤ := ![\n'+',\n'.join('!['+','.join(vec(row) for row in lam)+']' for _,lam,_,_,_ in out)+']\n')
 f.write('def logpowers : Fin 10 → Fin 7 → ℕ := ![\n'+',\n'.join(vec(p) for _,_,p,_,_ in out)+']\n')
 f.write('def curvatureY : Fin 10 → ℕ := '+vec([cy for _,_,_,cy,_ in out])+'\n')
 f.write('def curvatureT : Fin 10 → ℕ := '+vec([ct for _,_,_,_,ct in out])+'\n')
 f.write('end Cubic850.N32.Corners33\n')
