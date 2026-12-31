import Primos27

namespace Cubic850.N27
open Finset
variable {N W H : ℕ} {S : Fin W → ℕ}

theorem primePowerGain {p u v : ℕ} (e : Ix (N:=N) (S:=S)) {D : ℤ}
    (hp : p.Prime) (hu : p^v ∣ u) (hD : D ≠ 0)
    (h : gain u H e ∣ fac e*D) :
    (∑ i, (v*((e i).2.val/H) + padicValNat p ((e i).2.val/H).factorial)) ≤
      padicValNat p (∏ i, (e i).2.val.factorial) + padicValNat p D.natAbs := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := ∏ i, (e i).2.val.factorial
  have hf : f ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)
  have he : (p:ℤ)^(∑ i, (v*((e i).2.val/H) + padicValNat p ((e i).2.val/H).factorial)) ∣ gain u H e := by
    rw [←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro i _
    rw [pow_add,pow_mul (p:ℤ) v]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (by exact_mod_cast hu : (p:ℤ)^v ∣ u) _)
      (by exact_mod_cast (pow_padicValNat_dvd (p:=p) (n:=((e i).2.val/H).factorial)))
  have ht := Int.natAbs_dvd_natAbs.mpr (he.trans h)
  unfold fac at ht
  rw [←Nat.cast_prod] at ht
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  have hh := (padicValNat_dvd_iff_le (mul_ne_zero hf (Int.natAbs_ne_zero.mpr hD))).mp ht
  simpa only [padicValNat.mul hf (Int.natAbs_ne_zero.mpr hD)] using hh

theorem lowerFourPower {p u v : ℕ} (e : Ix (N:=N) (S:=S)) {D : ℤ}
    (hp : p.Prime) (hu : p^v ∣ u) (hD : D ≠ 0) (h : gain u H e ∣ fac e*D) :
    (∑ i, (v*((e i).2.val/H) +
      ((e i).2.val/H)/p + ((e i).2.val/H)/p^2 +
      ((e i).2.val/H)/p^3 + ((e i).2.val/H)/p^4)) ≤
      padicValNat p (∏ i, (e i).2.val.factorial) + padicValNat p D.natAbs := by
  refine le_trans (sum_le_sum (fun i (_ : i ∈ univ) => ?_)) (primePowerGain (H:=H) e hp hu hD h)
  have hh := factorialFour hp ((e i).2.val/H)
  omega

end Cubic850.N27
#print axioms Cubic850.N27.primePowerGain
#print axioms Cubic850.N27.lowerFourPower
