import ModelUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem valFactUnique119 {u v : ℕ} (X : FamilyUnique119 u v) (M : ℕ) (i : Fin 3) (q : ℕ) :
    (valUnique119 X M i).factorization q = (X.c i*X.d i).factorization q +
      if q ∈ X.S i then X.E M.totient i q + M*M.totient else 0 := by
  obtain ⟨hc,_,hd,_,hs⟩ := X.seed.1 i
  let e (p : ℕ) := X.E M.totient i p + M*M.totient
  have h (p : ℕ) (hp : p∈X.S i) : 0<p^(e p) := pow_pos (hs p hp).1.pos _
  have hn := Finset.prod_pos h
  change ((X.c i*X.d i)*(∏ p ∈ X.S i, p^e p)).factorization q =
    (X.c i*X.d i).factorization q + if q ∈ X.S i then e q else 0
  rw [Nat.factorization_mul (Nat.mul_pos hc hd.1).ne' hn.ne',Finsupp.add_apply,
    Nat.factorization_prod_apply (fun p hp => (h p hp).ne')]
  congr 1
  have hz (p : ℕ) (hp : p∈X.S i) (hneq : p≠q) : (p^e p).factorization q=0 := by
    rw [(hs p hp).1.factorization_pow,Finsupp.single_eq_of_ne hneq.symm]
  by_cases hq : q∈X.S i
  · rw [if_pos hq,Finset.sum_eq_single_of_mem q hq hz,Nat.factorization_pow_self (hs q hq).1]
  rw [if_neg hq]
  exact Finset.sum_eq_zero (fun p hp => hz p hp (fun hn => hq (hn ▸ hp)))

theorem sigValUnique119 {u v L M : ℕ} (X : FamilyUnique119 u v) (hm : 0<M)
    (hl : 0<L) (hd : L∣M.totient) (i : Fin 3) (q : ℕ) :
    (valUnique119 X M i).factorization q ≡ sigUnique119 X L i q [MOD L] := by
  rw [valFactUnique119]
  unfold sigUnique119
  split_ifs
  · have hh := (X.seed.2.2.1 i q).2 L M.totient hl (Nat.totient_pos.mpr hm) hd
    simpa only [add_zero] using
      (hh.add (dvd_mul_of_dvd_right hd M).modEq_zero_nat).add_left ((X.c i*X.d i).factorization q)
  exact Nat.ModEq.rfl

theorem unequalUnique119 {u v : ℕ} {X Y : FamilyUnique119 u v} {i j : Fin 3}
    (h : ¬sameUnique119 X Y i j) :
    ∃ L : ℕ, 0<L ∧ ∀ N : ℕ, 0<N → L∣N → ∀ t : ℕ, 0<t → N∣t →
      ∃ q ∈ (pool114 u v).primeFactors,
        ¬sigUnique119 X t i q ≡ sigUnique119 Y t j q [MOD N] := by
  unfold sameUnique119 at h
  push Not at h
  obtain ⟨L,hl,q,hq,hn⟩ := h
  refine ⟨L,hl,fun N _ hd t ht hnt => ⟨q,hq,?_⟩⟩
  intro he
  exact hn ((compatUnique119 X hl ht (hd.trans hnt) i q).symm.trans
    ((he.of_dvd hd).trans (compatUnique119 Y hl ht (hd.trans hnt) j q)))

end Stage119
