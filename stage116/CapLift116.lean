import LayerLift116

/-! The depth needed for a supported correction is bounded independently
of the exponent of the original modulus. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

theorem totientBoundLift116 {A : ℕ} (hA : 0<A) (h : ℕ) :
    (A^h).totient ∣ A.totient*A^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    by_cases hz : h=0
    · subst h
      rw [pow_one]
      exact dvd_mul_right _ _
    have ht := Nat.totient_gcd_mul_totient_mul A (A^h)
    rw [Nat.gcd_eq_left (dvd_pow_self _ hz),mul_assoc] at ht
    rw [pow_succ',Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hA) ht,mul_comm A,
      ←mul_assoc]
    exact Nat.mul_dvd_mul ih (dvd_refl _)

theorem indexBoundLift116 {A M h t p q : ℕ} (hA : 0<A) (hM : 0<M)
    (hdiv : M∣A^h) (hp : p.Prime)
    (hpA : ¬p∣A) (hq : q.Prime) (hqA : q∣A) :
    powerLiftIndex116 M t p q ≤ (q^((p-1)*A.totient)-1).factorization p := by
  let c := M/(t.gcd M)
  let a := q^((p-1)*A.totient)
  let b := (a-1).factorization p
  let y := q^((p-1)*c.totient)
  have hc : 0<c := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ hM)
  have h0 := Nat.sub_pos_of_lt hp.one_lt
  have ha : 1<a := Nat.one_lt_pow (Nat.mul_pos h0 (Nat.totient_pos.mpr hA)).ne' hq.one_lt
  have hy : 1<y := Nat.one_lt_pow (Nat.mul_pos h0 (Nat.totient_pos.mpr hc)).ne' hq.one_lt
  have he : ¬a ≡ 1 [MOD p^(b+1)] := by
    intro he
    exact (Nat.pow_succ_factorization_not_dvd (show a-1≠0 by omega) hp)
      ((Nat.modEq_iff_dvd' ha.le).mp he.symm)
  have hq' : q.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun h => hpA (h.trans hqA))).symm
  have hf : q^(p-1) ≡ 1 [MOD p] := by
    rw [←Nat.totient_prime hp]
    exact Nat.ModEq.pow_totient hq'
  have hg : a ≡ 1 [MOD p] := by
    unfold a
    rw [pow_mul]
    simpa only [one_pow] using hf.pow A.totient
  by_contra! hgt
  have hh : p^(b+1)∣y-1 :=
    (pow_dvd_pow _ (show b+1≤(y-1).factorization p from hgt)).trans (Nat.ordProj_dvd (y-1) p)
  have hl := ((Nat.modEq_iff_dvd' hy.le).mpr hh).symm
  have hdiv : c.totient ∣ A.totient*A^h :=
    (Nat.totient_dvd_of_dvd ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right t M)).trans hdiv)).trans
      (totientBoundLift116 hA h)
  obtain ⟨j,hj⟩ := hdiv
  have hj' : a^(A^h) ≡ 1^(A^h) [MOD p^(b+1)] := by
    unfold a
    rw [one_pow,←pow_mul,mul_assoc,hj,←mul_assoc,pow_mul]
    simpa only [one_pow] using hl.pow j
  have hpa : ¬p∣a := fun r => hpA ((hp.dvd_of_dvd_pow r).trans hqA)
  exact hpA (hp.dvd_of_dvd_pow (killReverse114 hp (Nat.succ_pos b) hpa (Or.inr hg) he hj'))

end Stage116
