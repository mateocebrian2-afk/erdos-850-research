import Period112

/-! The exact power test survives projection to partial exponent classes. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem sharp112 {Z v q a f : ℕ} (hq : q.Prime) (ha : 0<a)
    (hlt : v<Z) (hunit : ¬q∣v) (hf : 0<f) (hfn : ¬q∣f) (h2 : q=2 → f=1)
    (hlo : Z ≡ v [MOD q^a]) (hhi : ¬Z ≡ v [MOD q^(a+1)]) :
    Z^f ≡ v^f [MOD q^a] ∧ ¬Z^f ≡ v^f [MOD q^(a+1)] := by
  refine ⟨hlo.pow f,?_⟩
  rcases hq.eq_two_or_odd with h|h
  · simpa only [h2 h,pow_one] using hhi
  have hd := (Nat.modEq_iff_dvd' hlt.le).mp hlo.symm
  have hn : ¬q^(a+1)∣Z-v := fun h => hhi ((Nat.modEq_iff_dvd' hlt.le).mpr h).symm
  have hqZ : ¬q∣Z := by
    intro hz
    exact hunit ((hlo.of_dvd (dvd_pow_self _ ha.ne')).dvd_iff (dvd_refl q) |>.mp hz)
  letI : Fact q.Prime := ⟨hq⟩
  have hh := padicValNat.pow_sub_pow (Nat.odd_iff.mpr h) hlt
    ((dvd_pow_self q ha.ne').trans hd) hqZ hf.ne'
  rw [←Nat.factorization_def _ hq,←Nat.factorization_def _ hq,←Nat.factorization_def _ hq,
    Nat.factorization_eq_zero_of_not_dvd hfn,add_zero] at hh
  have hlt' := Nat.pow_lt_pow_left hlt hf.ne'
  intro hhe
  have hdiv := (Nat.modEq_iff_dvd' hlt'.le).mp hhe.symm
  rw [hq.pow_dvd_iff_le_factorization (by omega),hh] at hdiv
  exact hn ((hq.pow_dvd_iff_le_factorization (by omega)).mpr hdiv)

theorem project112 {v q a f t w n : ℕ} (hq : q.Prime) (ha : 0<a)
    (hn : 0<n) (_ht : 0<t) (hlt : v<w*n) (hunit : ¬q∣v)
    (hf : 0<f) (hfn : ¬q∣f) (h2 : q=2 → f=1)
    (hlo : w*n ≡ v [MOD q^a]) (hhi : ¬w*n ≡ v [MOD q^(a+1)])
    (hfix : ∀ p : ℕ, p.Prime → p∣n → p^(t*f) ≡ 1 [MOD q^(a+1)]) :
    let z := w*rep112 n t
    z^f ≡ v^f [MOD q^a] ∧ ¬z^f ≡ v^f [MOD q^(a+1)] := by
  have h (s : Finset ℕ) (hs : s⊆n.primeFactors) :
      (∏ p ∈ s, p^cap112 t (n.factorization p))^f ≡
      (∏ p ∈ s, p^n.factorization p)^f [MOD q^(a+1)] := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert p s hps ih =>
      have hpn := hs (Finset.mem_insert_self p s)
      have hp := Nat.prime_of_mem_primeFactors hpn
      have hp' := Nat.dvd_of_mem_primeFactors hpn
      have hpos := hp.factorization_pos_of_dvd hn.ne' hp'
      specialize ih (fun a h => hs (Finset.mem_insert_of_mem h))
      rw [Finset.prod_insert hps,Finset.prod_insert hps,mul_pow,mul_pow]
      apply Nat.ModEq.mul _ ih
      have h1 : n.factorization p=cap112 t (n.factorization p)+t*((n.factorization p-1)/t) := by
        unfold cap112
        have := Nat.mod_add_div (n.factorization p-1) t
        omega
      have he : n.factorization p*f=cap112 t (n.factorization p)*f+
          (t*f)*((n.factorization p-1)/t) := by
        conv => lhs;rw [h1,add_mul,mul_right_comm t _ f]
      rw [←pow_mul,←pow_mul,he,pow_add p,pow_mul p (t*f)]
      have hh := (hfix p hp hp').pow ((n.factorization p-1)/t)
      simpa only [one_pow,mul_one] using hh.symm.mul_left (p^(cap112 t (n.factorization p)*f))
  have hrep := h n.primeFactors fun _ h => h
  have hN := Nat.factorization_prod_pow_eq_self hn.ne'
  unfold Finsupp.prod at hN
  rw [Nat.support_factorization] at hN
  rw [hN] at hrep
  intro z
  have hz : z^f ≡ (w*n)^f [MOD q^(a+1)] := by
    unfold z
    rw [mul_pow,mul_pow]
    exact hrep.mul_left _
  obtain ⟨h1,h2'⟩ := sharp112 hq ha hlt hunit hf hfn h2 hlo hhi
  exact ⟨(hz.of_dvd (pow_dvd_pow _ (Nat.le_succ a))).trans h1,fun h => h2' (hz.symm.trans h)⟩

end Stage112
