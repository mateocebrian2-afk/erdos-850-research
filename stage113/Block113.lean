import Transfer113
import AllProbe113

/-! A missing compatibility at a prime of the normalized numerator.
This excludes the chosen representatives, even allowing their products. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

private theorem reduce113 {r s m : ℕ} (h : r^s ≡ 1 [MOD m]) (i : ℕ) :
    r^i ≡ r^(i%s) [MOD m] := by
  have hh := h.pow (i/s)
  rw [←pow_mul,one_pow] at hh
  have h1 := hh.mul_left (r^(i%s))
  rwa [←pow_add,Nat.mod_add_div,mul_one] at h1

theorem mod13Block113 : follows113 13 16 11 11 := by
  have h : ∀ i j : Fin 12, 11^i.val ≡ 11^j.val [MOD 13] →
      11^i.val ≡ 11^j.val [MOD 16] := by decide
  intro i j hh
  have h13 := reduce113 (show 11^12 ≡ 1 [MOD 13] by decide)
  have h16 := reduce113 (show 11^12 ≡ 1 [MOD 16] by decide)
  exact (h16 i).trans ((h ⟨i%12,by omega⟩ ⟨j%12,by omega⟩
    ((h13 i).symm.trans (hh.trans (h13 j)))).trans (h16 j).symm)

theorem forced13Block113 {u k : ℕ} (he : 2^k=3135*u+1) : 13∣u := by
  have h : ∀ i : Fin 36, 2^i.val ≡ 1 [MOD 95] → 2^i.val ≡ 1 [MOD 13] := by decide
  have hh : 2^k ≡ 1 [MOD 95] := by rw [he];unfold Nat.ModEq;omega
  have h95 := reduce113 (show 2^36 ≡ 1 [MOD 95] by decide) k
  have h13 := reduce113 (show 2^36 ≡ 1 [MOD 13] by decide) k
  have ht := h13.trans (h ⟨k%36,by omega⟩ (h95.symm.trans hh))
  rw [he] at ht
  unfold Nat.ModEq at ht
  omega

theorem reject113 {k u R : ℕ} (hk : 0<k) (he : 2^k=3135*u+1)
    (hr : 0<R) (hs : ∀ p : ℕ, p.Prime → p∣R → paired113 13 16 11 11 p)
    (hm : R ≡ 3192*u+1 [MOD 16] ∨ R ≡ 3080*u+1 [MOD 16]) :
    ¬ R ≡ 1 [MOD u] := by
  intro h
  have h1 := h.of_dvd (forced13Block113 he)
  obtain ⟨i,hi,hi'⟩ := total113 hr hs
  have h2 := hi'.trans (mod13Block113 i 0 (hi.symm.trans (by simpa using h1)))
  rw [pow_zero] at h2
  have h3 := dvd_pow_self 2 hk.ne'
  rw [he] at h3
  unfold Nat.ModEq at hm h2
  omega

theorem products113 {k u e f : ℕ} (hk : 0<k) (he : 2^k=3135*u+1)
    (hm : 11^e*19^f ≡ 3192*u+1 [MOD 16] ∨ 11^e*19^f ≡ 3080*u+1 [MOD 16]) :
    ¬ 11^e*19^f ≡ 1 [MOD u] := by
  apply reject113 hk he (by positivity) _ hm
  intro p hp h
  rcases hp.dvd_mul.mp h with h|h
  · have h' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp (hp.dvd_of_dvd_pow h)
    subst p
    exact ⟨1,by decide,by decide⟩
  have h' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp (hp.dvd_of_dvd_pow h)
  subst p
  exact ⟨11,by decide,by decide⟩

end Stage113
