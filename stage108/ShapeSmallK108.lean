import Threshold107

/-! When X divides B, matching the central valuations outside 3
leaves only three possible ratios K/X² for 9 not dividing K. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

theorem shapeSmallK108 {X K : ℕ} (hX : 0<X) (hK : 0<K) (h9 : ¬9∣K)
    (hd : X∣K) (hv : ∀ p : ℕ, p.Prime → p∣K → p≠3 →
      K.factorization p=2*X.factorization p) :
    K=X^2 ∨ K=3*X^2 ∨ 3*K=X^2 := by
  have h3 : K.factorization 3≤1 := by
    by_contra! h
    exact h9 ((Nat.prime_three.pow_dvd_iff_le_factorization hK.ne').mpr
      (show 2≤K.factorization 3 by omega))
  have hX3 : X.factorization 3≤K.factorization 3 :=
    (Nat.factorization_le_iff_dvd hX.ne' hK.ne').mpr hd 3
  have ha (p : ℕ) (hp : p≠3) : K.factorization p=2*X.factorization p := by
    by_cases h : p.Prime
    · by_cases hk : p∣K
      · exact hv p h hk hp
      rw [Nat.factorization_eq_zero_of_not_dvd hk,Nat.factorization_eq_zero_of_not_dvd
        (show ¬p∣X from fun h' => hk (h'.trans hd))]
    · rw [Nat.factorization_eq_zero_of_not_prime _ h,Nat.factorization_eq_zero_of_not_prime _ h]
  by_cases hk : K.factorization 3=0
  · left
    apply Nat.factorization_inj hK.ne' (pow_ne_zero _ hX.ne')
    ext p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases hp : p=3
    · subst p;omega
    exact ha p hp
  by_cases hx : X.factorization 3=0
  · right;left
    apply Nat.factorization_inj hK.ne' (Nat.mul_ne_zero (by decide) (pow_ne_zero _ hX.ne'))
    ext p
    rw [Nat.factorization_mul (by decide : (3:ℕ)≠0) (by positivity),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.prime_three.factorization]
    by_cases hp : p=3
    · subst p;rw [Finsupp.single_eq_same];omega
    rw [Finsupp.single_eq_of_ne hp,zero_add]
    exact ha p hp
  right;right
  apply Nat.factorization_inj (Nat.mul_ne_zero (by decide) hK.ne') (pow_ne_zero _ hX.ne')
  ext p
  rw [Nat.factorization_mul (by decide : (3:ℕ)≠0) hK.ne',Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.prime_three.factorization]
  by_cases hp : p=3
  · subst p;rw [Finsupp.single_eq_same];omega
  rw [Finsupp.single_eq_of_ne hp,zero_add]
  exact ha p hp

end Stage108
