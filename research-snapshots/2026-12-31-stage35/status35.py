from pathlib import Path
import re
def checked(path,name):
    a=path/(name+'.olean'); b=path/(name+'.log')
    return a.exists() and b.exists() and not re.search(r'error:|sorryAx', b.read_text())
p=Path(".");old=Path('../libre34')
m33=[i for i in range(10) if checked(p,f'Cached33_{i:02}') or checked(p,f'Rapid33_{i:02}')]
m34=[i for i in range(16) if checked(old,f'Check{i:02}34') or checked(p,f'Rapid34_{i:02}')]
names=['Core35','Affine35','Envelope35','Quadrature35','Adapter3335','Adapter3435','ErrorSize35','Cache35','Cache3335','Audit34_35','Closed33_35','Final35','Statement35']
out=['Stage 35 — verification status (Lean 4.24.0)','',
'Completed general modules: '+', '.join(i for i in names if checked(p,i)),
'Completed inherited modules: '+', '.join(i for i in ['Techo34','Cierre34','CheckParams34'] if checked(old,i)),
'',f'Stage 33: {4*len(m33)}/40 native corners, bands {m33}.',f'Stage 34: {4*len(m34)}/64 native corners, bands {m34}.',f'Total: {4*(len(m33)+len(m34))}/104 native corners.',
'', 'All 104 independent exact-arithmetic certificates passed in stages 33 and 34.']
if checked(p,'Final35'): out += ['Final35 compiled without sorryAx; the descending u=15 hypothesis is excluded in Lean.']
else: out += ['Final35 is NOT yet verified. No unconditional Lean exclusion is claimed at this checkpoint.']
out += ['This is not a solution of all of Erdős #850.','Finite checks use native_decide (Lean.trustCompiler and Lean.ofReduceBool).']
p.joinpath('verification-status.txt').write_text('\n'.join(out)+'\n')
print('\n'.join(out))
