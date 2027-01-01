import Fibre98

/-! A two-position control where both multiplier lists are nonempty. -/
namespace Stage98
set_option maxHeartbeats 1500000

theorem finiteFibre98 {F b u e : ℕ} (hf : 0<F) (hb : 0<b) (hl : b≤2^e) :
    u∈fibre98 F b ↔ 0<u ∧ F*u<b ∧ b-F*u∣b^e := by
  rw [memFibre98 hb hf,localEntry98 hb hf]
  constructor
  · rintro ⟨hu,ht,ha,hs⟩
    refine ⟨hu,ht,?_⟩
    apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
    intro p hp
    by_cases hd : p∣b-F*u
    · have h := (hp.pow_dvd_iff_le_factorization ha.ne').mpr
        (le_rfl : (b-F*u).factorization p≤_)
      have hv := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        ((Nat.pow_le_pow_left hp.two_le _).trans ((Nat.le_of_dvd ha h).trans
          ((Nat.sub_le _ _).trans hl)))
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact hv.trans (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd hb.ne' (hs p hp hd)))
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
  rintro ⟨hu,ht,hd⟩
  exact ⟨hu,ht,by omega,fun _ hp h => hp.dvd_of_dvd_pow (h.trans hd)⟩

theorem rows4374 (u : ℕ) :
    (u∈fibre98 210 4374 ↔ u=19) ∧ (u∈fibre98 210 4375 ↔ u=15 ∨ u=20) := by
  rw [finiteFibre98 (e:=13) (by decide) (by decide) (by decide),
      finiteFibre98 (e:=13) (by decide) (by decide) (by decide)]
  by_cases hu : u≤20
  · interval_cases u <;> decide
  omega

theorem incompatible4374 {u v : ℕ} (hu : u∈fibre98 210 4374) (hv : v∈fibre98 210 4375) :
    ¬u ≡ v [MOD 3] := by
  rw [(rows4374 u).1.mp hu]
  rcases (rows4374 v).2.mp hv with rfl|rfl <;> decide

theorem noPair4374 {x : ℕ} (hx : 0<x) (hxy : x<4374)
    (hs : ∀ i : ℕ, i≤1 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣4374+i)) : False := by
  have h (i p : ℕ) (hi : i≤1) (hp : p.Prime) (hd : p∣4374+i) : p∣4374-x := by
    rw [show 4374-x=4374+i-(x+i) by omega]
    exact Nat.dvd_sub hd ((hs i hi p hp).mpr hd)
  have hr : 210∣4374-x := by
    have := h 0 2 (by decide) (by decide) (by decide)
    have := h 0 3 (by decide) (by decide) (by decide)
    have := h 1 5 (by decide) (by decide) (by decide)
    have := h 1 7 (by decide) (by decide) (by decide)
    omega
  obtain ⟨u,hu⟩ := hr
  have hr' (i : ℕ) (hi : i≤1) : u∈fibre98 210 (4374+i) := by
    have hb : 0<4374+i := by omega
    rw [memFibre98 hb (by decide),localEntry98 hb (by decide),
      show 4374+i-210*u=x+i by omega]
    exact ⟨by omega,by omega,by omega,fun p hp => (hs i hi p hp).mp⟩
  exact incompatible4374 (hr' 0 (by decide)) (hr' 1 (by decide)) (Nat.ModEq.refl _)

end Stage98
