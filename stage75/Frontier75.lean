import HalfFrontier74
import Gap75
namespace Stage75
open Stage74
set_option maxHeartbeats 1500000

def covered75 (z : ℕ×ℕ) : Bool :=
  decide (3 ≤ z.1 ∧ z.1 ≤ 15 ∧ z.1%2=1 ∧ (z.1+2)*6<z.2 ∧ z.2-6*z.1≤40*6)

/-- The only properties needed of the 137-element list are
    inherited already from its first filter. -/
theorem mem75 {u d : ℕ} (h : (u,d)∈remaining74) :
    covered75 (u,d) = true := by
  have H := (List.mem_filter.mp h).1
  have H := (List.mem_filter.mp H).1
  have H := (List.mem_filter.mp H).1
  have H := (List.mem_filter.mp H).1
  have H := (List.mem_filter.mp H).1
  have H := (List.mem_filter.mp H).1
  have H := (List.mem_filter.mp H).2
  simp only [Stage70.chart68,decide_eq_true_eq] at H
  simp only [covered75,decide_eq_true_eq]
  omega

theorem none75 : remaining74.filter (fun z => !covered75 z) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨u,d⟩ h
  obtain ⟨h,h'⟩ := List.mem_filter.mp h
  simp [mem75 h] at h'

theorem exclude137 (p q a c d t u : ℕ)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (ha : 4≤a) (hca : c<a) (htu : u≤t) (hto : Odd t)
    (hheight : 2^a≤p^3) (hprior : (u,d)∈remaining74)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) : False := by
  have H := mem75 hprior
  simp only [covered75,decide_eq_true_eq] at H
  obtain ⟨hu,hu',ho,hbd,hw⟩ := H
  exact gap75 p q a 6 c d t u hp hpmin (by decide) ha hca htu
    ⟨hu,hu',Nat.odd_iff.mpr ho⟩ hto hheight hbd hw hx hy

end Stage75
#print axioms Stage75.none75
#print axioms Stage75.exclude137

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem Stage75.count75 : Stage74.remaining74.length = 137 := by decide +kernel
#print axioms Stage75.count75
