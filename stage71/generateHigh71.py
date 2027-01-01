from fractions import Fraction
from pathlib import Path
M=8**5*120
M2=4**9
C=M*M//M2
assert M*M==C*M2
depth=6
def coeff(m,u,M):
 c=[Fraction(M)]
 for j in range(1,depth):
  c.append(c[-1]*Fraction(u+m*(j-1),m*j))
 assert all(x.denominator==1 for x in c)
 return [int(x) for x in c]
p=Path(__file__).parent
rows={(m,u):coeff(m,u,M) for m in (4,8) for u in range(3,16,2)}
s=['import HalfTail70','namespace Stage71','open Stage70 Finset','set_option maxHeartbeats 0','set_option maxRecDepth 8192',f'def highScale71 : Nat := {M}',f'def highFactor71 : Nat := {C}','def highCoeff71 (m u j : Nat) : Nat :=','  (match m,u with']
for (m,u),c in rows.items():s.append(f'  | {m},{u} => [{",".join(map(str,c))}]')
s+=['  | _,_ => []).getD j 0','','def highTail71 (m u k : Nat) (x : Int) : Int :=','  ∑ j ∈ range k, (-1:Int)^j*(highCoeff71 m u j:Int)*x^j','']
s+=['''theorem highConst71 (m u : Nat) (hm : m=4∨m=8) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    highCoeff71 m u 0=highScale71 := by
  rcases hm with rfl|rfl <;> rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem highCoeffBound71 (m u j : Nat) (hm : m=4∨m=8)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : j<6) :
    0<highCoeff71 m u j ∧ 2*highCoeff71 m u j<970000000000000 := by
  have Htab : ∀ (v : Fin 9) (w : Fin 16) (z : Fin 6), (v.val=4∨v.val=8) →
    (3≤w.val ∧ w.val≤15 ∧ w.val%2=1) →
    0<highCoeff71 v.val w.val z.val ∧ 2*highCoeff71 v.val w.val z.val<970000000000000 := by decide
  exact Htab ⟨m,by omega⟩ ⟨u,by have := hu.2.1; omega⟩ ⟨j,hj⟩ hm ⟨hu.1,hu.2.1,Nat.odd_iff.mp hu.2.2⟩
''']
for m in (4,8):
 if m==4:
  rhs='(highFactor71:Int)*halfTail70 u 6 x'
 else:
  rhs='(highScale71:Int)*highTail71 4 u 6 x'
 s += [f'theorem squareFull{m}_71 (u : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) :',
       f'    ∃ R : Int, (highTail71 {m} u 6 x)^2={rhs}+x^6*R := by',
       '  rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl']
 for u in range(3,16,2):
  a=[(-1)**j*v for j,v in enumerate(rows[m,u])]
  aa=[sum(a[i]*a[n-i] for i in range(len(a)) if 0<=n-i<len(a)) for n in range(2*depth-1)]
  target=coeff(2,u,M2) if m==4 else rows[4,u]
  f=C if m==4 else M
  assert aa[:depth]==[f*(-1)**j*v for j,v in enumerate(target)]
  R=aa[depth:]
  s.append('  · refine ⟨'+' + '.join(f'({v}:Int)*x^{j}' for j,v in enumerate(R)) + ',?_⟩')
  s.append('    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]')
  s.append('    ring')
s+=['#print axioms Stage71.squareFull4_71','#print axioms Stage71.squareFull8_71','end Stage71']
(p/'HighPolynomial71.lean').write_text('\n'.join(s)+'\n')
print('M',M,'C',C,'max doubled coefficient',2*max(max(v) for v in rows.values()))
