import TransferDual113

/-! A lower bound on the part of the endpoint quotient that survives
the first two levels of the central projection. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem gapDual113 {u v d n L Q H g : ℕ} (hu : 0<u) (hv : 0<v)
    (hd : 0<d) (hl : 0<L) (ev : v=d*L) (en : n=d+u*H)
    (eQ : Q=L+u*(n+d)*g^2) (eq : d^2*Q=L*n^2+u*(n+d)) :
    u*g^2*Nat.gcd Q (L*H^2) < (2*v+u)*Q := by
  let S := (2*v+u)*u*H+d*(2*u+v)
  have he : d^2*Q=L*H^2*u^2+S := by
    unfold S
    rw [eq,en,ev]
    ring
  have hdv : Nat.gcd Q (L*H^2) ∣ d^2*Q :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  rw [he] at hdv
  have hs : Nat.gcd Q (L*H^2) ∣ S :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)).mp hdv
  have hlt : u*g^2*S < (2*v+u)*Q := by
    rw [show (2*v+u)*Q = u*g^2*S + ((2*v+u)*L+3*u*v*d*g^2) by
      unfold S
      rw [eQ,en]
      ring]
    exact Nat.lt_add_of_pos_right (by positivity)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (show 0<S by unfold S;positivity) hs)) hlt

theorem deepDual113 {u v d n L Q H g : ℕ} (hu : 0<u) (hv : 0<v)
    (hd : 0<d) (hl : 0<L) (hH : 0<H) (ev : v=d*L) (en : n=d+u*H)
    (eQ : Q=L+u*(n+d)*g^2) (eq : d^2*Q=L*n^2+u*(n+d))
    (hsize : 2*v+u ≤ u*g^2) :
    ∃ p : ℕ, p.Prime ∧ L.factorization p+2*H.factorization p<Q.factorization p := by
  have hlt := gapDual113 hu hv hd hl ev en eQ eq
  have hn : ¬Q∣L*H^2 := by
    intro ht
    rw [Nat.gcd_eq_left ht] at hlt
    exact hlt.not_ge (Nat.mul_le_mul_right _ hsize)
  by_contra! h
  apply hn
  apply (Nat.factorization_prime_le_iff_dvd (show Q≠0 by omega)
    (show L*H^2≠0 by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul hl.ne' (by positivity),Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul]
  exact h p hp

end Stage113
