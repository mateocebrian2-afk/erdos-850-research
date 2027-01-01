"""Generate two polynomial certificates on 0 <= y <= x^2."""
from math import comb
from pathlib import Path
import sympy as s
from makeGrowth90 import P, x, y, z, lean, header, dest
code='import GrowthForm90\n\n'+header
for name,sign in [('upper',-1),('lower',1)]:
    Q=s.Poly(1893375*x**17 + sign*P.as_expr(),x,y)
    polys=[]
    for j in range(9):
        A=sum(comb(8-b,j-b)*v*x**(a+2*b)
              for (a,b),v in Q.terms() if b<=j)
        polys.append(A.expand())
        B=s.Poly(A.subs(x,z+2),z)
        assert B.TC()>0 and min(B.coeffs())>0
        code+=f'''
private theorem {name}Band{j} {{x : ℤ}} (hx : 2 ≤ x) :
    0 < {lean(A.expand())} := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ x=z+2 := ⟨x-2,by omega,by omega⟩
  have H : 0 < {lean(B.as_expr())} := by positivity
  convert H using 1
  ring
'''
    signstr='+' if sign==1 else '-'
    code+=f'''
theorem {name}Band90 {{x y : ℤ}} (hx : 2 ≤ x) (hy : 0 < y) (h : y ≤ x^2) :
    0 < 1893375*x^17 {signstr} growthForm90 x y := by
  have hx0 : 0 < x := by omega
  have hz : 0 ≤ x^2-y := by omega
  apply pos_of_mul_pos_right _ (show (0:ℤ) ≤ x^16 by positivity)
'''
    for j,A in enumerate(polys):
        code+=f'  have h{j} := {name}Band{j} hx\n'
    body=' +\n      '.join(f'({lean(A)}) * (x^2-y)^{8-j} * y^{j}' for j,A in enumerate(polys))
    code+=f'''  have H : 0 <
      {body} := by positivity
  convert H using 1
  unfold growthForm90
  ring
'''
code+='\nend Stage90\n'
(dest/'Band90.lean').write_text(code)
