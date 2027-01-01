"""Generate exact polynomial identities. Lean checks the coefficients from scratch."""
from math import comb
from pathlib import Path
import sympy as s
x, y, z = s.symbols('x y z')
# At (0,0) require i+5j >= 15. Use odd parity to pair the other two centers.
mons = [(i,j) for j in range(9) for i in range(18-2*j)
        if (i+j)%2 and i+5*j>=15]
conditions = [(a,b) for b in range(3) for a in range(15-5*b)]
matrix = s.Matrix([[comb(i,a)*comb(j,b) for i,j in mons] for a,b in conditions])
v, = matrix.nullspace()
P = s.Poly(s.expand(sum(c*x**i*y**j for (i,j),c in zip(mons,v))*1893375), x,y,domain='ZZ')
def lean(f):
    return str(f).replace('**','^')
dest = Path(__file__).parent
header = '''namespace Stage90
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
'''
code = '''import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic

''' + header + '''
/-- Centered auxiliary polynomial for one-sided fifth powers. -/
def growthForm90 (x y : ℤ) : ℤ :=
  ''' + lean(P.as_expr()) + '''
'''
(dest/'GrowthForm90.lean').write_text(code+'\nend Stage90\n')
code = 'import GrowthForm90\n\n' + header + '''
private theorem combine90 {x y e : ℤ} (h : y ∣ e*x^5) (A B C D : ℤ) :
    y^3 ∣ e^3 * (x^15*A + x^10*y*B + x^5*y^2*C + y^3*D) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k^3*A + e*k^2*B + e^2*k*C + e^3*D,?_⟩
  calc
    _ = (e*x^5)^3*A + e*(e*x^5)^2*y*B + e^2*(e*x^5)*y^2*C + e^3*y^3*D := by ring
    _ = _ := by rw [hk]; ring
'''
for nm,k in [('left',1),('center',0),('right',-1)]:
    Q=s.Poly(P.as_expr().subs({x:x+k,y:y+k}),x,y)
    g=[0]*4
    for (a,b),c in Q.terms():
        j=min(3,b)
        assert a>=15-5*j
        g[j]+=c*x**(a-15+5*j)*y**(b-j)
    code+=f'''
theorem {nm}Form90 {{x y e : ℤ}} (h : y ∣ e*x^5) :
    y^3 ∣ e^3 * growthForm90 ({lean(x+k)}) ({lean(y+k)}) := by
  have H := combine90 h
    ''' + '\n    '.join('('+lean(f)+')' for f in g)+'''
  convert H using 1
  unfold growthForm90
  ring
'''
(dest/'GrowthLocal90.lean').write_text(code+'\nend Stage90\n')
code='import GrowthForm90\n\n'+header
for nm,f,goal in [('positive',P.as_expr(),'0 < growthForm90 x y'),
        ('bound',1893375*x*(y**3-y)**3-y*P.as_expr(),'y * growthForm90 x y < 1893375*x*((y-1)*y*(y+1))^3')]:
    Q=s.Poly(f.subs(y,x**2+z).expand().subs(x,x+2),x,z)
    assert min(Q.coeffs())>0 and Q.TC()>0
    code+=f'''
theorem {nm}Form90 {{x y : ℤ}} (hx : 2 ≤ x) (hy : x^2 ≤ y) :
    {goal} := by
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℤ, 0 ≤ a ∧ x=a+2 := ⟨x-2,by omega,by omega⟩
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℤ, 0 ≤ b ∧ y=x^2+b := ⟨y-x^2,by omega,by omega⟩
  let R : ℤ :=
    '''+lean(Q.as_expr()).replace('x','a').replace('z','b').replace(' + ',' +\n    ')+'''
  have hp : 0 < R := by unfold R; positivity
  ''' + ('apply sub_pos.mp\n  ' if nm=='bound' else '') + '''convert hp using 1
  rw [hb',ha']
  unfold R growthForm90
  ring
'''
(dest/'GrowthSign90.lean').write_text(code+'\nend Stage90\n')
