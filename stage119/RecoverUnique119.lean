import MainUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem coeffUnique119 {u v : ℕ} {X Y : FamilyUnique119 u v}
    (hP : 0<pool114 u v) (hs : X.S=Y.S)
    (hc : X.c=Y.c) (i : Fin 3) (he : sameUnique119 X Y i i) :
    X.c i*X.d i=Y.c i*Y.d i := by
  let a := X.c i*X.d i
  let b := Y.c i*Y.d i
  have H (U : FamilyUnique119 u v) : supported114 (pool114 u v) (U.c i*U.d i) := by
    obtain ⟨hc,hcv,hd,_,_⟩ := U.seed.1 i
    refine ⟨Nat.mul_pos hc hd.1,?_⟩
    intro p hp h
    rcases hp.dvd_mul.mp h with h|h
    · exact (h.trans hcv).trans (show v∣pool114 u v by
        unfold pool114;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    exact (hd.2 p hp h).trans (baseDvd114 _ _ _)
  have heq : a.factorization=b.factorization := by
    ext q
    by_cases h : q ∈ (pool114 u v).primeFactors
    · by_cases hq : q ∈ X.S i
      · have hk (U : FamilyUnique119 u v) (hu : q∈U.S i) :
            (U.c i*U.d i).factorization q=(U.c i).factorization q := by
          obtain ⟨h0,_,hd,_,hp⟩ := U.seed.1 i
          rw [Nat.factorization_mul h0.ne' hd.1.ne',Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (hp _ hu).2.2,add_zero]
        unfold a b
        rw [hk X hq,hk Y (hs ▸ hq),hc]
      have ht := orderUnique119 he h hq (by rw [←hs];exact hq) 1
      rwa [valFactUnique119,valFactUnique119,←hs,if_neg hq,if_neg hq,add_zero,add_zero] at ht
    have hz (U : FamilyUnique119 u v) : (U.c i*U.d i).factorization q=0 := by
      by_cases hp : q.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          h (Nat.mem_primeFactors.mpr ⟨hp,(H U).2 _ hp hd,hP.ne'⟩))
      exact Nat.factorization_eq_zero_of_non_prime _ hp
    exact (hz X).trans (hz Y).symm
  exact (Nat.factorization_prod_pow_eq_self (H X).1.ne').symm.trans
    ((congrArg (fun f : ℕ →₀ ℕ => f.prod (· ^ ·)) heq).trans
      (Nat.factorization_prod_pow_eq_self (H Y).1.ne'))

theorem recoverUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hh : centerUnique119 X Y W) (hs : X.S=Y.S)
    {Z T : ℕ → ℕ} (he : periodicData118 (u:=u) (v:=v) X.S X.c X.d Z X.E)
    (ht : periodicData118 (u:=u) (v:=v) Y.S Y.c Y.d T Y.E) :
    X.c=Y.c ∧ X.d=Y.d ∧
    (∀ L : ℕ, 0<L → ∀ i : Fin 3, ∀ q ∈ X.S i, X.E L i q=Y.E L i q) ∧
    (∀ M : ℕ, 0<M → ∀ i : Fin 3, valUnique119 X M i=valUnique119 Y M i) ∧
    (∀ M : ℕ, 0<M → Z M=T M) := by
  have hz := mainUnique119 hu hv hc hne hP hd hw hh hs he ht
  have hc' : X.c=Y.c := by
    funext i
    have hx := (startProfile118 hv he _ hP (dvd_refl _)).2 i
    rw [hz _ (Nat.mul_pos hv hP)] at hx
    exact hx.symm.trans ((startProfile118 hv ht _ hP (dvd_refl _)).2 i)
  have hs' (q : ℕ) (hq : q∈X.S 0) : q ∉ Y.S 2 := by
    rw [←hs]
    intro hq'
    exact (by decide : (0:Fin 3) ≠ 2) (X.seed.2.1 0 2 q
      ((X.seed.1 0).2.2.2.2 _ hq).1 (Or.inl hq) (Or.inl hq'))
  have ha (i : Fin 3) := coeffUnique119 hP hs hc' i
    (fixedUnique119 hv hc hne hP hd hw hh hs' he i)
  refine ⟨hc',?_,exponentsUnique119 hP hd hw hh hs ha,valuesUnique119 hP hd hw hh hs ha,hz⟩
  funext i
  apply Nat.eq_of_mul_eq_mul_left (X.seed.1 i).1
  exact (ha i).trans (by rw [hc'])

end Stage119
