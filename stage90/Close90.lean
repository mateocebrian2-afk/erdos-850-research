import Pairs90
import Close88

namespace Stage90
open Cubic850 Real

/-- Include the cubic case and remove the ordering hypothesis with stage 88.
    The list count itself was certified by the kernel in Pairs90. -/
theorem finite90 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hshift : 2*u < t) :
    9 ≤ u ∧ b < d ∧ b ≤ 498 ∧ u ≤ 1084 ∧
    (b*u < 6508 ∨ (b ≤ 132 ∧ u ≤ 75)) ∧
    (b,u) ∈ pairs90 ∧ log d < 53 ∧ d < 104200000000000000000000 := by
  obtain ⟨hu9,hbd⟩ :=
    Stage88.orientation88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho h3 hx hy
  have H : (p,q,a,b,c,d,t,u,r) ∈ Family850 :=
    ⟨hp,hq,h5,h11,ha,hc,hb,hb0,by omega,hr,hu,ho,hshift,hx,hy⟩
  obtain ⟨hb',hu',hbu,hl,hlim⟩ := box90 H hbd hu9
  exact ⟨hu9,hbd,hb',hu',hbu,member90 hb hb0 hb' hu9 hu' ho h3 hbu,hl,hlim⟩

end Stage90
#print axioms Stage90.finite90
