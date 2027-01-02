import Threshold107

/-! A central rise beyond six tests the ratio K/X² modulo q². -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

theorem congruenceSmallK108 {x y q K s u v B : ℕ} (hb : 0<B)
    (hB : y+1=(x+1)*B) (hq : rise106 x y 1 q 6) (hqk : q^2∣K)
    (he : s*B+K=(K+s)*(x+1)^2) (hr : u*K=v*(x+1)^2) :
    v ≡ u*s [MOD q^2] := by
  have ha := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
  have hv := hq.2.2
  rw [hB,Nat.factorization_mul (by omega) hb.ne',Finsupp.add_apply] at hv
  have hd : (x+1)^2∣u*s*B := by
    apply (Nat.dvd_add_left (dvd_mul_left ((x+1)^2) v)).mp
    rw [←hr,mul_assoc,←mul_add,he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨R,hR⟩ := hd
  have hr' : R+v=u*(K+s) := by
    apply Nat.mul_left_cancel (show 0<(x+1)^2 by positivity)
    linarith only [hR,hr,congrArg (u * ·) he]
  have hqr : q^2∣R := by
    by_cases hz : R=0
    · rw [hz];exact dvd_zero _
    have hd' : B∣(x+1)^2*R := by rw [←hR];exact dvd_mul_left _ _
    have hf := (Nat.factorization_le_iff_dvd hb.ne' (Nat.mul_ne_zero (by positivity) hz)).mpr hd' q
    rw [Nat.factorization_mul (by positivity) hz,Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hf
    exact (hq.1.pow_dvd_iff_le_factorization hz).mpr (by omega)
  have h := hqr.modEq_zero_nat.add_right v
  rw [zero_add,hr',mul_add] at h
  exact h.symm.trans (by simpa using (dvd_mul_of_dvd_right hqk u).modEq_zero_nat.add_right (u*s))

theorem smallCompareSmallK108 {q s u v : ℕ} (hq : q.Prime)
    (hs : s=1 ∨ s=2) (hu : u=1 ∨ u=3) (hv : v=1 ∨ v=3)
    (he : v ≡ u*s [MOD q^2]) : v=u*s := by
  rcases eq_or_ne q 2 with h|h
  · subst q
    rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      (revert he; decide)
  have hg : 9≤q^2 := by have := hq.two_le;exact Nat.pow_le_pow_left (by omega : 3≤q) 2
  change v%q^2=(u*s)%q^2 at he
  rwa [Nat.mod_eq_of_lt (by omega : v<q^2),Nat.mod_eq_of_lt
    (by rcases hs with rfl|rfl <;> omega : u*s<q^2)] at he

end Stage108
