import Mathlib.Data.Nat.Log
import Mass91
import Convex91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

private theorem riseVal91 {x y p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : p.Prime) (hd : p ∣ upperPart90 x y) :
    5*x.factorization p < y.factorization p := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  have hv := hp.factorization_pos_of_dvd he.ne' hd
  unfold upperPart90 at hv
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow] at hv
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul] at hv
  omega

/-- At each prime of the excess, the gap has exactly the multiplicity
    of the lower entry. A logarithmic exponent therefore suffices. -/
theorem localSaturation91 {x y k : ℕ} (hx : 0 < x) (hxy : x < y)
    (hk : Nat.log 2 (y-x) ≤ k) :
    Nat.gcd ((upperPart90 x y)^k) (y-x) = upperBase91 x y := by
  have hy : 0 < y := hx.trans hxy
  have hd := Nat.sub_pos_of_lt hxy
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_right _ hd).ne' (upperBasePos91 x y).ne'
  intro p
  rw [Nat.factorization_gcd (by positivity) hd.ne', Nat.factorization_pow,upperBaseVal91]
  simp only [Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hdiv : p ∣ upperPart90 x y
    · have h := congrArg (fun n : ℕ => n.factorization p) (Nat.gcd_self_sub_left hxy.le)
      dsimp only at h
      rw [Nat.factorization_gcd hd.ne' hy.ne', Nat.factorization_gcd hx.ne' hy.ne'] at h
      simp only [Finsupp.inf_apply] at h
      have hr := riseVal91 hx hy hp hdiv
      have htp : p^((y-x).factorization p) ∣ y-x :=
        (hp.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl
      have htlog := Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hd htp))
      have hv := Nat.le_mul_of_pos_right k (hp.factorization_pos_of_dvd he.ne' hdiv)
      rw [if_pos hdiv,min_eq_right ((htlog.trans hk).trans hv)]
      omega
    rw [if_neg hdiv,Nat.factorization_eq_zero_of_not_dvd hdiv]
    simp
  rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime x hp]
  simp

private theorem baseSquare91 {x y p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : p.Prime) (h : p ∣ upperBase91 x y) : p^2 ∣ y := by
  have hv := hp.factorization_pos_of_dvd (upperBasePos91 x y).ne' h
  rw [upperBaseVal91] at hv
  split at hv
  · rename_i hdiv
    have hr := riseVal91 hx hy hp hdiv
    exact (hp.pow_dvd_iff_le_factorization hy.ne').mpr (by omega)
  omega

private theorem pairBase91 {x y z w : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (h : y<w) (h' : w≤y+2) :
    Nat.Coprime (upperBase91 x y) (upperBase91 z w) := by
  apply Nat.coprime_of_dvd'
  intro p hp h0 h1
  have hpow := Nat.dvd_sub (baseSquare91 hz hw hp h1) (baseSquare91 hx hy hp h0)
  have hle := Nat.le_of_dvd (by omega : 0 < w-y) hpow
  have hp4 := Nat.pow_le_pow_left hp.two_le 2
  omega

/-- The three bases are pairwise coprime, even when the two endpoint
    excesses share 2. Hence one gcd recovers their full product. -/
theorem saturation91 {x y k : ℕ} (hx : 0 < x) (hxy : x < y) (hk : Nat.log 2 (y-x) ≤ k) :
    Nat.gcd ((excess90 x y)^k) (y-x) =
      upperBase91 x y * upperBase91 (x+1) (y+1) * upperBase91 (x+2) (y+2) := by
  let d := y-x
  let E (i : ℕ) := upperPart90 (x+i) (y+i)
  let R (i : ℕ) := upperBase91 (x+i) (y+i)
  have hr (i : ℕ) : Nat.gcd ((E i)^k) d = R i := by
    have hi : y+i-(x+i)=y-x := by omega
    have H := localSaturation91 (k:=k) (by omega : 0<x+i) (by omega : x+i<y+i) (by rwa [hi])
    rwa [hi] at H
  change Nat.gcd ((excess90 x y)^k) d = R 0 * R 1 * R 2
  apply Nat.dvd_antisymm
  · have hep : excess90 x y ∣ E 0*E 1*E 2 := by
      rw [mul_assoc]
      exact (Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul (dvd_refl _) (Nat.lcm_dvd_mul _ _))
    apply (Nat.gcd_dvd_gcd_of_dvd_left d (pow_dvd_pow_of_dvd hep k)).trans
    rw [mul_pow,mul_pow,← hr 0,← hr 1,← hr 2]
    exact (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
      (mul_dvd_mul (Nat.gcd_mul_left_dvd_mul_gcd _ _ _) (dvd_refl _))
  have hpart (i : ℕ) (hi : E i ∣ excess90 x y) : R i ∣ Nat.gcd ((excess90 x y)^k) d := by
    rw [← hr]
    exact Nat.gcd_dvd_gcd_of_dvd_left d (pow_dvd_pow_of_dvd hi k)
  have h0 := hpart 0 (Nat.dvd_lcm_left _ _)
  have h1 := hpart 1 ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
  have h2 := hpart 2 ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  have hc (i j : ℕ) (h : i < j) (h' : j ≤ 2) : Nat.Coprime (R i) (R j) := by
    unfold R
    apply pairBase91 <;> omega
  have h01 := hc 0 1 (by decide) (by decide)
  have h02 := hc 0 2 (by decide) (by decide)
  have h12 := hc 1 2 (by decide) (by decide)
  exact (Nat.coprime_mul_iff_left.mpr ⟨h02,h12⟩).mul_dvd_of_dvd_of_dvd
    (h01.mul_dvd_of_dvd_of_dvd h0 h1) h2

/-- Both height bounds with the full multiplicities from the lower triple. -/
theorem fullControl91 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1)) :
    let S := upperBase91 x y * upperBase91 (x+1) (y+1) * upperBase91 (x+2) (y+2)
    (y+1 ≤ (x+1)^2 → (gMass91 x y * S^4)^3 < 15147000*(x+1)^17) ∧
    ((x+1)^2 ≤ y+1 → (gMass91 x y * S^4)^3 < 15147000*(x+1)*(y+1)^8) := by
  have H := control91 hx hxy hs (Nat.log 2 (y-x))
  rw [saturation91 hx hxy le_rfl] at H
  exact H

end Stage91
#print axioms Stage91.saturation91
#print axioms Stage91.fullControl91
