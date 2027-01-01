import Main82
import Plus82

namespace Stage82
open Cubic850 Stage79 Stage80 Stage81
set_option maxHeartbeats 2400000

/-- Eliminate 23 of the 24 specified multipliers. No global
    logarithmic forms estimate is needed to test a given candidate. -/
theorem among82 {p q a c d t r k : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hs : screen82)
    (hg : t-3=Nat.gcd (t-3) (p-1)*k) (hk : k ∈ choices81 35) : k=1 := by
  obtain ⟨_,ht,hl⟩ := periodFilter82 h hpmin hs
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk).1
  have hn35 := List.mem_range.mp hn
  have hp := Nat.odd_iff.mp (h.1.odd_of_ne_two (by omega))
  have he : 2 ∣ Nat.gcd (t-3) (p-1) := Nat.dvd_gcd (by omega) (by omega)
  apply smooth82 ht hl _ (by omega) (by omega)
  rw [hg]
  exact Nat.mul_dvd_mul he (dvd_refl _)

/-- The three-column estimate together with the field check
    identifies the common period with the true order of three. -/
theorem orderRigidity82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hm : scope80 p) (hs : screen82) :
    (t-3)/Nat.gcd (t-3) (p-1)=1 ∧ t-3 ∣ p-1 ∧
    t-3=orderOf (3:ZMod p) ∧ t-3=2*orderOf (9:ZMod p) ∧
    p^6 ∣ 3^((t-3)/2)+1 ∧ padicValNat p (3^(t-3)-1)=6 ∧
    c=3 ∧ a%12=1 ∧ (a/6*d)%210=2 ∧ p%24=7 := by
  obtain ⟨ha,hc,_,ht,_,he,hdiv,hk⟩ := minimum82 h hpmin hca hm hs
  obtain ⟨hp24,hplus,hord⟩ := plus82 h hpmin hca ha ht
  obtain ⟨_,ha12,hR⟩ := binary82 h hpmin hca hs
  refine ⟨hk,hdiv,he.trans hord.symm,he,?_,(valuations79 h hpmin hca).2.1,hc,ha12,hR,hp24⟩
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact hplus

end Stage82
#print axioms Stage82.among82
#print axioms Stage82.orderRigidity82
