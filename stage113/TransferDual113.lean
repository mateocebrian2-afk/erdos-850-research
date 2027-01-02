import LucasDual113

/-! Away from 3 the Lucas tests have a precision determined by the
slope and the endpoint quotient, independently of the lower triple. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem swapDual113 {M E C H L : ℕ} (h : M∣E+C*H) (hc : M.Coprime C) (k : ℕ) :
    M∣L^k*H^(k+1) ↔ M∣L^k*E^(k+1) := by
  have he : -(↑(C*H) : ℤ) ≡ E [ZMOD M] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,←Nat.cast_add]
    exact Int.natCast_dvd_natCast.mpr h
  have ht' := ((he.pow (k+1)).mul_left ((↑L:ℤ)^k))
  have hw : (M : ℤ) ∣ ((↑L:ℤ)^k)*(-(↑(C*H) : ℤ))^(k+1) ↔
      (M : ℤ) ∣ ((↑L:ℤ)^k)*(↑E:ℤ)^(k+1) := by
    rw [←Int.modEq_zero_iff_dvd,←Int.modEq_zero_iff_dvd]
    exact ⟨ht'.symm.trans,ht'.trans⟩
  rw [Int.natCast_dvd,Int.natCast_dvd] at hw
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast] at hw
  rw [mul_pow,mul_left_comm] at hw
  exact (Iff.intro (fun h => dvd_mul_of_dvd_right h (C^(k+1)))
    (hc.pow_right (k+1)).dvd_of_dvd_mul_left).trans hw

theorem transferDual113 {u v d n L Q H g : ℕ} (hc : u.Coprime v)
    (ev : v=d*L) (en : n=d+u*H)
    (eg : u*d^2*g^2+v=L*n+u)
    (eq : d*Q=2*u+v+u*H*(2*L+d*u*g^2))
    (hH : ∀ p : ℕ, p.Prime → p∣Q → p∣H)
    (hE : ∀ p : ℕ, p.Prime → p∣Q → p∣2*u+v)
    {M : ℕ} (hM : M∣Q) (h3 : ¬3∣M) (k : ℕ) :
    M∣L^k*H^(k+1) ↔ M∣L^k*(2*u+v)^(k+1) := by
  apply swapDual113 (C:=u*(2*L+d*u*g^2))
  · rw [show 2*u+v+u*(2*L+d*u*g^2)*H=d*Q by rw [eq];ring]
    exact dvd_mul_of_dvd_right hM _
  apply Nat.coprime_of_dvd
  intro p hp hpm h
  have hq := hpm.trans hM
  have he := hE p hp hq
  have hpu : ¬p∣u := by
    intro ht
    have hv := (Nat.dvd_add_right (dvd_mul_of_dvd_right ht 2)).mp he
    exact hp.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd ht hv)
  have hk := (hp.dvd_mul.mp h).resolve_left hpu
  have hj : p∣2*v+u := by
    have h' := dvd_mul_of_dvd_right hk d
    have hid : d*(2*L+d*u*g^2)=2*v+u+L*u*H := by
      rw [en,ev] at eg
      rw [ev]
      linarith only [eg]
    rw [hid] at h'
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (hH p hp hq) _)).mp h'
  have h' := Nat.dvd_sub (dvd_mul_of_dvd_right he 2) hj
  rw [show 2*(2*u+v)-(2*v+u)=3*u by omega] at h'
  have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    ((hp.dvd_mul.mp h').resolve_right hpu)
  exact h3 (hp3 ▸ hpm)

end Stage113
