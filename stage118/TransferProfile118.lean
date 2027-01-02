import SelectProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

theorem precisionProfile118 {l : Ultrafilter ℕ} (ht : (l : Filter ℕ) ≤ atTop)
    (P : ℕ) {M : ℕ} (hm : 0<M) : ∀ᶠ n in (l : Filter ℕ), M∣P*n.factorial := by
  filter_upwards [(eventually_ge_atTop M).filter_mono ht] with n hn
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hm hn) _

theorem transferProfile118 {M p a d t : ℕ} (hp : p.Prime)
    (ha : 0<a) (he : a.factorization p=d.factorization p)
    (hd : p^(d.factorization p+1)∣M) (ht : a ≡ t [MOD M]) :
    t.factorization p = d.factorization p := by
  have hn : ¬p^(d.factorization p+1)∣t := by
    rw [←ht.dvd_iff hd,←he]
    exact Nat.pow_succ_factorization_not_dvd ha.ne' hp
  have ht0 : t≠0 := by
    intro hz
    rw [hz] at hn
    exact hn (dvd_zero _)
  have hlo : d.factorization p ≤ t.factorization p := by
    rw [←hp.pow_dvd_iff_le_factorization ht0,←ht.dvd_iff
      ((pow_dvd_pow _ (Nat.le_succ (d.factorization p))).trans hd),←he]
    exact Nat.ordProj_dvd a p
  rw [hp.pow_dvd_iff_le_factorization ht0] at hn
  omega

theorem eventualProfile118 {l : Ultrafilter ℕ} (ht : (l : Filter ℕ) ≤ atTop)
    {P d : ℕ} {S : Finset ℕ} {a t : ℕ → ℕ}
    (ha : ∀ n : ℕ, 0<a n) (hh : ∀ n : ℕ, a n ≡ t n [MOD P*n.factorial])
    (he : ∀ᶠ n in (l : Filter ℕ), ∀ p : ℕ, p ∉ S → (a n).factorization p=d.factorization p) :
    ∀ᶠ n in (l : Filter ℕ), ∀ p ∈ P.primeFactors, p ∉ S →
      (t n).factorization p = d.factorization p := by
  apply (eventually_all_finset _).mpr
  intro p hp
  have hpp := (Nat.mem_primeFactors.mp hp).1
  filter_upwards [he,precisionProfile118 ht P (pow_pos hpp.pos (d.factorization p+1))] with n hn hd
  exact fun hp' => transferProfile118 hpp (ha n) (hn p hp') hd (hh n)

end Stage118
