import Check88
import Primitive88
import Exceptions88
import Dyadic88
import Late88

namespace Stage88
open Cubic850
set_option maxHeartbeats 2000000

/-- All the computational hypotheses are isolated in two explicit checks. -/
theorem ofChecks88 (hs : exCheck88 = true) (hcheck : Checks88)
    {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 < u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hdb : d < b) : False := by
  obtain ⟨hr1,hdo,_,htc,ha5,hao,hna,_,hpq,_,_,h3d,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht hu.le ho hx hy
  have hcop := htc.coprime_dvd_right h3
  have ht3 := Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm
  have hu9 : 9 ≤ u := by have := Nat.odd_iff.mp ho; omega
  have hx' : 2^a*p^b+1=3*q := by simpa [hr1] using hx
  have h8 := shift88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu9 ho hx hy hdb
  have hbu := Stage87.multiple87 hp hq h5 h11 ha hc hb hb0 hd hr ht hu.le ho h3 hx hy hdb
  have H : ExInput88 p q a b c d t u := ⟨hao,hna,hb,hb0,hdo,ht3,h3,ho,h8,hbu,hx',hy⟩
  have havoid : ∀ l : ℕ, l.Prime → 5≤l → l≤500000 → l-1∣2661120 → p≠l ∧ q≠l :=
    fun l hl h5' hl' hv => exUnits88 H hp h5 ha5 hs l hl h5' hl'
      (dvd_trans hv (by decide : 2661120 ∣ 5322240))
  obtain ⟨A,R,T,hA,hAeq,_,_,hT8,hT3,_,hT,_,hf⟩ :=
    projectLift88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu.le ho h3 hx hy hdb
      (by decide : 0 < 2661120) (by decide) havoid
  have he := Nat.mul_div_cancel' hb
  obtain ⟨hm,hd',hod,hg,hdd⟩ := primitive88 (m:=b/6)
    (by rw [he]; exact hdb) hdo hu ho h3 (by rw [he]; exact hbu)
  have hw : Witness88 A ((b/6)/Nat.gcd (b/6) d) (d/Nat.gcd (b/6) d) u R T := by
    refine ⟨hT8,hT3,?_,?_,?_,hf⟩
    · intro hdiv
      obtain ⟨ht1,hu77⟩ := h3d (dvd_trans hdiv hdd)
      exact ⟨hu77,ht1 ▸ hT⟩
    · intro h
      exact dyadic88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu9 ho hx hy hdb
        (hT.of_dvd (by decide : 256 ∣ 2661120)) (hAeq.symm.trans h)
    · intro h
      exact dyadicFive88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu9 ho hx hy hdb
        (hT.of_dvd (by decide : 64 ∣ 2661120)) (hAeq.symm.trans h)
  obtain ⟨hu23,ht21⟩ := force88 hcheck hA hm hd' hod hg hw hT
  exact late88 h5 hdb hu23 h3 ht21 hcop hpq hy

/-- The projective sieve and the cubic interpolation eliminate all 181 pairs. -/
theorem exclusion88 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 < u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hdb : d < b) : False :=
  ofChecks88 exEval88 checked88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho h3 hx hy hdb

/-- Include the cubic case and rule out the diagonal by parity. -/
theorem noLower88 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hdb : d ≤ b) : False := by
  rcases hu.eq_or_lt with rfl|hu
  · exact Stage87.noCubic87 hp hq h5 h11 ha hc hb hb0 hd hr ht hx hy
  have hod := (algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht hu.le ho hx hy).2.1
  have := Nat.odd_iff.mp hod
  exact exclusion88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho h3 hx hy (by omega)

/-- Necessary orientation for an odd multiple of three. -/
theorem orientation88 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) : 9 ≤ u ∧ b < d := by
  have hne : u ≠ 3 := by
    rintro rfl
    exact Stage87.noCubic87 hp hq h5 h11 ha hc hb hb0 hd hr ht hx hy
  have := Nat.odd_iff.mp ho
  exact ⟨by omega,lt_of_not_ge (noLower88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho h3 hx hy)⟩

end Stage88
#print axioms Stage88.ofChecks88
#print axioms Stage88.exclusion88
#print axioms Stage88.noLower88
#print axioms Stage88.orientation88
