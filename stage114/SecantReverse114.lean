import MainReverse114
import CoreGroup114

/-! Any exponent killing a nontrivial principal residue must be divisible
by the residue characteristic. No restriction on the prime 2. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

private theorem secantReverse114 {A B p : ℕ} (h : A ≡ B [MOD p]) (f : ℕ) :
    ∃ R : ℕ, A^(f+1)+B*R=B^(f+1)+A*R ∧ R ≡ (f+1)*A^f [MOD p] := by
  induction f with
  | zero => exact ⟨1,by ring,by norm_num;exact Nat.ModEq.rfl⟩
  | succ f ih =>
    obtain ⟨R,he,hr⟩ := ih
    refine ⟨A^(f+1)+B*R,?_,?_⟩
    · rw [pow_succ A (f+1),pow_succ B (f+1)]
      linarith only [congrArg (fun z => B*z) he]
    exact ((h.symm.mul hr).add_left (A^(f+1))).trans (by ring_nf;exact Nat.ModEq.rfl)

theorem killReverse114 {A B p a f : ℕ} (hp : p.Prime) (ha : 0<a)
    (hunit : ¬p∣A) (hlo : p=2 ∨ A ≡ B [MOD p]) (hhi : ¬A ≡ B [MOD p^a])
    (hf : A^f ≡ B^f [MOD p^a]) : p∣f := by
  by_contra hn
  cases f with
  | zero => exact hn (dvd_zero _)
  | succ f =>
    have hb : ¬p∣B := by
      intro h
      have hh := hf.dvd_iff (dvd_pow_self p ha.ne')
      exact hunit (hp.dvd_of_dvd_pow (hh.mpr (dvd_pow h (Nat.succ_ne_zero f))))
    have he : A ≡ B [MOD p] := by
      rcases hlo with rfl|h
      · unfold Nat.ModEq;omega
      exact h
    obtain ⟨R,hR,hr⟩ := secantReverse114 he f
    have hu : ¬p∣R := by
      intro h
      exact hunit (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp
        ((hr.dvd_iff (dvd_refl _)).mp h)).resolve_left hn))
    have hh : B*R ≡ A*R [MOD p^a] :=
      hf.add_left_cancel (by rw [hR])
    exact hhi (Nat.ModEq.cancel_right_of_coprime (hp.coprime_pow_of_not_dvd hu).symm hh.symm)

end Stage114
