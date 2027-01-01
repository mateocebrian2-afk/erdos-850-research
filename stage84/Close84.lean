import Main84
import Checked84

namespace Stage84
open Cubic850

private theorem nextDivisor84 (x : ℕ) (h : 100<x) (hd : x ∣ 221760) : 105 ≤ x := by
  by_contra! hsmall
  interval_cases x <;> norm_num at hd

/-- The surviving part of the reduced exponent must be large even
    when both original exponents are arbitrarily large. -/
theorem cubic84 {p q a c d t r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hm : 0 < m) (hx : 2^a*p^(6*m)+1 = 3^r*q) (hy : 2^c*p^d+1 = 3^t*q^3) :
    105 ≤ Nat.gcd (m / Nat.gcd m d) 221760 :=
  nextDivisor84 _ (ofChecks84 hp hq h5 h11 ha hc hd hr ht hm hx hy auxEval84 checked84)
    (Nat.gcd_dvd_right _ _)

/-- Weaker necessary condition independent of d. -/
theorem lower84 {p q a c d t r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hm : 0 < m) (hx : 2^a*p^(6*m)+1 = 3^r*q) (hy : 2^c*p^d+1 = 3^t*q^3) :
    105 ≤ Nat.gcd m 221760 := by
  apply (cubic84 hp hq h5 h11 ha hc hd hr ht hm hx hy).trans
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
    (Nat.gcd_dvd_right _ _)

theorem family84 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) : 630≤b := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,_,_,ht,hx,hy⟩ := H
  obtain ⟨m,rfl⟩ := h6
  have hm : 0<m := by omega
  have h := lower84 hp hq h5 h11 ha hc (by omega) hr (by omega) hm hx hy
  have := Nat.le_of_dvd hm (Nat.gcd_dvd_left m 221760)
  omega

end Stage84
#print axioms Stage84.cubic84
#print axioms Stage84.lower84
#print axioms Stage84.family84
