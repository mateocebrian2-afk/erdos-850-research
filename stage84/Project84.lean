import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

namespace Stage84

set_option maxHeartbeats 1300000

/-- The factor 385 of the period contains each of 5,7,11 to the first power.
    All its divisors are therefore coprime to their complements in 5322240. -/
theorem divisors84 {δ : ℕ} (h : δ ∣ 385) :
    δ ∈ [1,5,7,11,35,55,77,385] ∧ (5322240/δ).Coprime δ := by
  have hall : (List.range 386).all (fun n =>
    decide (n ∣ 385 → n ∈ [1,5,7,11,35,55,77,385] ∧ (5322240/n).Coprime n)) = true := by
    decide +kernel
  have hb : δ ≤ 385 := Nat.le_of_dvd (by decide) h
  exact of_decide_eq_true (List.all_eq_true.mp hall δ (List.mem_range.mpr (by omega))) h

/-- Removing powers of two and three from the common modulus preserves
    the gcd of the period and any exponent prime to six. -/
theorem gcdPeriod84 {d : ℕ} (ho : d%2=1) (ht : d%3≠0) :
    Nat.gcd d 5322240 = Nat.gcd d 385 := by
  have h2 : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h3 : Nat.Coprime 3 d :=
    (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (by omega)
  have h : Nat.Coprime 13824 d := (h2.pow_left 9).mul_left (h3.pow_left 3)
  rw [Nat.gcd_comm d 5322240, show 5322240=13824*385 by decide,
      h.gcd_mul_left_cancel 385, Nat.gcd_comm]

private theorem inverse84 {a n : ℕ} (h : a.Coprime n) :
    ∃ b : ℕ, a*b ≡ 1 [MOD n] := by
  obtain ⟨v,h0,h1⟩ := Nat.chineseRemainder h 0 1
  obtain ⟨b,hb⟩ := Nat.modEq_zero_iff_dvd.mp h0
  exact ⟨b,hb ▸ h1⟩

/-- Normalize the primitive pair (d,m) modulo the whole period.
    On the primes dividing d we use m instead, so no inverse of a
    nonunit is required. The multiplier can always be taken positive. -/
theorem project84 {m d : ℕ} (hmd : m.Coprime d) (ho : d%2=1) (ht : d%3≠0) :
    ∃ δ e : ℕ, δ ∈ [1,5,7,11,35,55,77,385] ∧ δ = Nat.gcd d 385 ∧
      0<e ∧ d*e ≡ δ [MOD 5322240] ∧ m*e ≡ 1 [MOD δ] := by
  let δ := Nat.gcd d 5322240
  have hδ : δ = Nat.gcd d 385 := gcdPeriod84 ho ht
  have hδd : δ ∣ d := Nat.gcd_dvd_left _ _
  have hδM : δ ∣ 5322240 := Nat.gcd_dvd_right _ _
  obtain ⟨hlist,hcrt⟩ := divisors84 (show δ ∣ 385 by rw [hδ]; exact Nat.gcd_dvd_right _ _)
  have hdiv : (d/δ).Coprime (5322240/δ) :=
    Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by decide)))
  obtain ⟨a,ha⟩ := inverse84 hdiv
  obtain ⟨b,hb⟩ := inverse84 (hmd.coprime_dvd_right hδd)
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hcrt a b
  let e := 5322240*1+r
  have he : e ≡ r [MOD 5322240] := Nat.ModEq.self_mul_add
  have h1 := (he.of_dvd (Nat.div_dvd_of_dvd hδM)).trans hr
  have h2 := (he.of_dvd hδM).trans hr'
  refine ⟨δ,e,hlist,hδ,by unfold e; omega,?_,(h2.mul_left m).trans hb⟩
  have H := ((h1.mul_left (d/δ)).trans ha).mul_left' δ
  rw [← Nat.mul_assoc,Nat.mul_div_cancel' hδd,Nat.mul_one,Nat.mul_div_cancel' hδM] at H
  exact H

end Stage84
#print axioms Stage84.divisors84
#print axioms Stage84.gcdPeriod84
#print axioms Stage84.project84
