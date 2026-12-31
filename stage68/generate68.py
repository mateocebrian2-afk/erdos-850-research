from pathlib import Path
from math import comb
root=Path(__file__).parent
src=root.parent/'stage67'
s=(src/'NegativeTail67.lean').read_text()
s=s.replace('Stage67','Stage68').replace('67','68').replace('30','40')
s=s.replace('u=3 ∨ u=5 ∨ u=7','3≤u ∧ u≤15 ∧ Odd u').replace('u=3∨u=5∨u=7','3≤u ∧ u≤15 ∧ Odd u')
a=s.index('  rcases hu with rfl'); b=s.index('/-- The omitted',a)
proof='  have H : u=3∨u=5∨u=7∨u=9∨u=11∨u=13∨u=15 := by\n    obtain ⟨hl,hh,ho⟩ := hu\n    rcases ho with ⟨r,hr⟩\n    omega\n  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl\n'
for u in range(3,16,2):
 c=[sum(comb(u,i)*(-1)**(n-i)*comb(u+n-i-1,n-i) for i in range(u+1) if 0<=n-i<40) for n in range(40,40+u)]
 proof+='  · refine ⟨'+' + '.join(f'({v}:Int)*x^{j}' for j,v in enumerate(c))+',?_⟩\n    norm_num [negTail68,Finset.sum_range_succ,Nat.choose]\n    ring\n'
s=s[:a]+proof+'\n'+s[b:]
a=s.index('  have hu0',s.index('theorem coefBound68')); b=s.index('#print axioms',a)
s=s[:a]+'''  have H : u<16 := by omega
  have Htab : ∀ (v : Fin 16) (w : Fin 40), 2*Nat.choose (v.val+w.val-1) w.val<970000000000000 := by
    decide
  exact Htab ⟨u,H⟩ ⟨j,hj⟩

'''+s[b:]
# omega does not intros conjunction automatically? use hu.2.1
s=s.replace('have H : u<16 := by omega','have H : u<16 := by have := hu.2.1; omega')
(root/'NegativeTail68.lean').write_text(s)
s=(src/'PTail67.lean').read_text().replace('67','68').replace('Stage68','Stage68').replace('30','40').replace('u=3∨u=5∨u=7','3≤u ∧ u≤15 ∧ Odd u')
# Shift bounds remain as original.
s=s.replace('by rcases hu with h|h|h <;> omega','by have := hu.1; omega')
(root/'PTail68.lean').write_text(s)
s=(src/'LowPlan67.lean').read_text().replace('lowGapPlan67','lowGapPlan68').replace('lowFeasible67','lowFeasible68').replace('372','309').replace('0.8','0.942').replace('1.02','1.135').replace('2.451','2.708').replace('≤56','≤62').replace('11532','9579').replace('0.05','0.06')
(root/'LowPlan68.lean').write_text(s)
