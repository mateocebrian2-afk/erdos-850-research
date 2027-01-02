import SplitOdd108

/-! The modulus 48 follows by multiplying the restrictions on prime divisors. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

private theorem residue16Odd108 {w : ℕ} (hw : 0<w)
    (hs : ∀ p : ℕ, p.Prime → p∣w → p%8=1 ∨ p%8=7) :
    w^2 ≡ 1 [MOD 16] := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases hw' : w=1
    · rw [hw',one_pow]
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hw'
    obtain ⟨z,hz⟩ := hpd
    have hz0 : 0<z := Nat.pos_of_mul_pos_left (a:=p) (by omega)
    have hlt : z<w := by rw [hz];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hz0
    have hz' := ih z hlt hz0 (fun r hr hd => hs r hr (by rw [hz];exact dvd_mul_of_dvd_right hd _))
    have hp' : p^2 ≡ 1 [MOD 16] := by
      have hh := hs p hp (by rw [hz];exact dvd_mul_right _ _)
      rcases hh with hh|hh
      · rw [show p=8*(p/8)+1 by omega,show (8*(p/8)+1)^2=16*(4*(p/8)^2+p/8)+1 by ring]
        simpa using (dvd_mul_right 16 (4*(p/8)^2+p/8)).modEq_zero_nat.add_right 1
      rw [show p=8*(p/8)+7 by omega,show (8*(p/8)+7)^2=16*(4*(p/8)^2+7*(p/8)+3)+1 by ring]
      simpa using (dvd_mul_right 16 (4*(p/8)^2+7*(p/8)+3)).modEq_zero_nat.add_right 1
    rw [hz,mul_pow]
    simpa using hp'.mul hz'

theorem modulusOdd108 {K w : ℕ} (hK : K=w^2)
    (hp : ∀ p : ℕ, p.Prime → p∣K → p%8=1 ∨ p%8=7) :
    K%48=1 := by
  have h3 : ¬3∣K := by
    intro hd
    have := hp 3 Nat.prime_three hd
    omega
  have hw : 0<w := by
    by_contra! h
    rw [show w=0 by omega] at hK
    norm_num at hK
    omega
  have h16 := residue16Odd108 hw (fun p h hd => hp p h (by rw [hK];exact dvd_pow hd (by decide)))
  change w^2%16=1 at h16
  have h3' : K%3=1 := by
    have h : K%3=0 ∨ K%3=1 := by
      rw [hK,pow_two,Nat.mul_mod]
      rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with hh|hh|hh <;> rw [hh] <;> decide
    omega
  omega

end Stage108
