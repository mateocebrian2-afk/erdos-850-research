import Cubic87
import Direct86

namespace Stage87
open Cubic850

/-- In the strict lower orientation the 630 cutoff needs no
    computational sieve and no lower bound for p other than five. -/
theorem lowerBranch87 {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 630 ≤ d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3)
    (hdb : d < b) : False := by
  obtain ⟨_,_,_,hcop,_,_,_,_,hpq,_,hgap,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 (by omega) hr ht
      (by decide) (by decide) hx hy
  obtain ⟨_,_,_,_,_,_,_,_,_,hac,_⟩ := positive_core hp hq h5 h11 ha hc hb hb0
    (by omega) hr (by decide) (by decide) (by omega) hx hy
  have H : (p,q,a,b,c,d,t,3,r) ∈ Family850 :=
    ⟨hp,hq,h5,h11,ha,hc,hb,hb0,by omega,hr,by decide,by decide,by omega,hx,hy⟩
  have hv := Stage86.ratioDirect86 H (hac hdb).le (by omega)
  rw [min_eq_right hdb.le] at hv
  exact large87 h5 hcop (by omega) (by omega) hpq hy

/-- The two original equations exclude every d ≥ 630, without an ordering premise. -/
theorem exclude87 {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 630 ≤ d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3) : False := by
  have hdb := (Stage86.strict86 hp hq h5 h11 ha hc hb hb0 (by omega) hr ht hx hy).1
  exact lowerBranch87 hp hq h5 h11 ha hc hb hb0 hd hr ht hx hy hdb

end Stage87
#print axioms Stage87.lowerBranch87
#print axioms Stage87.exclude87
