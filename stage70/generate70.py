from fractions import Fraction
from math import comb
from pathlib import Path
M=4**9
depth=10
coeffs={}
for u in range(3,16,2):
 c=[Fraction(M)]
 for j in range(1,depth):
  c.append(c[-1]*Fraction(u+2*(j-1),2*j))
 assert all(x.denominator==1 for x in c)
 coeffs[u]=[int(x) for x in c]
print('maximum doubled coefficient',2*max(max(v) for v in coeffs.values()))
p=Path(__file__).parent
s=['import Mathlib.Tactic','import Mathlib.Data.ZMod.Basic','namespace Stage70','open Finset','set_option maxHeartbeats 0','set_option maxRecDepth 8192','def scale70 : Nat := 262144','']
s+=['def halfCoeff70 (u j : Nat) : Nat :=','  (match u with']
for u,c in coeffs.items():s.append(f'  | {u} => [{",".join(map(str,c))}]')
s+=['  | _ => []).getD j 0','','def halfTail70 (u k : Nat) (x : Int) : Int :=','  ∑ j ∈ range k, (-1:Int)^j*(halfCoeff70 u j:Int)*x^j','']
s+=['''theorem halfValues70 (u : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) : u=3∨u=5∨u=7∨u=9∨u=11∨u=13∨u=15 := by
  obtain ⟨hl,hh,ho⟩ := hu
  rcases ho with ⟨r,hr⟩
  omega

theorem halfConst70 (u : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    halfCoeff70 u 0=scale70 := by
  rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem halfCoeffBound70 (u j : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : j<10) :
    0<halfCoeff70 u j ∧ 2*halfCoeff70 u j<970000000000000 := by
  have Htab : ∀ (v : Fin 16) (w : Fin 10), (3≤v.val ∧ v.val≤15 ∧ v.val%2=1) →
    0<halfCoeff70 v.val w.val ∧ 2*halfCoeff70 v.val w.val<970000000000000 := by decide
  exact Htab ⟨u,by have := hu.2.1; omega⟩ ⟨j,hj⟩ ⟨hu.1,hu.2.1,Nat.odd_iff.mp hu.2.2⟩

theorem fullHalf70 (u : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    ∃ R : Int, (1+x)^u*(halfTail70 u 10 x)^2=(scale70:Int)^2+x^10*R := by
  rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl''']
for u,c in coeffs.items():
 a=[(-1)**j*v for j,v in enumerate(c)]
 aa=[sum(a[i]*a[n-i] for i in range(len(a)) if 0<=n-i<len(a)) for n in range(2*depth-1)]
 pol=[sum(comb(u,i)*aa[n-i] for i in range(u+1) if 0<=n-i<len(aa)) for n in range(u+len(aa))]
 assert pol[:depth]==[M*M]+[0]*(depth-1)
 R=pol[depth:]
 s.append('  · refine ⟨'+' + '.join(f'({v}:Int)*x^{j}' for j,v in enumerate(R)) + ',?_⟩')
 s.append('    norm_num [halfTail70,halfCoeff70,scale70,Finset.sum_range_succ]')
 s.append('    ring')
s+=['','#print axioms Stage70.fullHalf70','end Stage70']
(p/'HalfPolynomial70.lean').write_text('\n'.join(s)+'\n')
