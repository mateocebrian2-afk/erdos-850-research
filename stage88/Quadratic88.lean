import Short88
import Reverse88

namespace Stage88
open Cubic850
set_option maxHeartbeats 1500000

/-- A uniform quadratic separation, independent of the order of t and u.
    At b ≥ 630 the orientation already follows from the product bound. -/
theorem quadratic88 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb630 : 630 ≤ b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) :
    29*b^2 < 230*d := by
  have hb0 : 0 < b := by omega
  have hbd : b ≤ d := by
    by_contra! h
    have := Stage87.multiple87 hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho h3 hx hy h
    exact this.not_ge (Nat.mul_le_mul hb630 hu)
  by_cases hs : t ≤ 2*u
  · exact (short88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho h3 hx hy hbd hs (by omega)).2.2
  have H : (p,q,a,b,c,d,t,u,r) ∈ Family850 :=
    ⟨hp,hq,h5,h11,ha,hc,hb,hb0,by omega,hr,hu,ho,by omega,hx,hy⟩
  rcases lt_or_ge b 3125 with h|h
  · have := reverseStrong88 H hbd h3 hb630
    have hsq : b^2 ≤ 3125*b := by rw [sq]; exact Nat.mul_le_mul_right _ h.le
    omega
  · have := reverseQuartic88 H hbd h3 h
    have hsq : b^2 ≤ b^4 := Nat.pow_le_pow_right hb0 (by decide)
    omega

end Stage88
#print axioms Stage88.quadratic88
