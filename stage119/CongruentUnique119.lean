import OrientUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem centralUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) : sameUnique119 X Y 1 1 := by
  by_contra h
  obtain ⟨L,hl,hL⟩ := unequalUnique119 h
  have hm := Nat.mul_pos (by decide : 0<2) hl
  obtain ⟨p,hp,hp',hpm,H⟩ := hd _ W hl hw _ _ _
    (hL _ hl (dvd_refl _) _ hm (dvd_mul_left _ _))
    (hL _ hl (dvd_refl _) _ hm (dvd_mul_left _ _))
  rw [←Nat.totient_prime hp] at hpm
  have hx := H _ _ _ (supportUnique119 X p 1) (supportUnique119 Y p 1) (supportUnique119 Y p 1)
    (fun q _ => sigValUnique119 X hp.pos hm hpm 1 q)
    (fun q _ => sigValUnique119 Y hp.pos hm hpm 1 q)
    (fun q _ => sigValUnique119 Y hp.pos hm hpm 1 q)
  exact hx.1 (hc p hp hp')

theorem orderUnique119 {u v : ℕ} {X Y : FamilyUnique119 u v} {i j : Fin 3}
    (hs : sameUnique119 X Y i j) {q : ℕ} (hq : q ∈ (pool114 u v).primeFactors)
    (ha : q ∉ X.S i) (hb : q ∉ Y.S j) (M : ℕ) :
    (valUnique119 X M i).factorization q=(valUnique119 Y M j).factorization q := by
  let a := (X.c i * X.d i).factorization q
  let b := (Y.c j * Y.d j).factorization q
  have he := hs (a+b+1) (Nat.succ_pos _) q hq
  unfold sigUnique119 at he
  rw [if_neg ha,if_neg hb,add_zero,add_zero] at he
  rw [valFactUnique119,valFactUnique119,if_neg ha,if_neg hb,add_zero,add_zero]
  change a=b
  change a%(a+b+1)=b%(a+b+1) at he
  rwa [Nat.mod_eq_of_lt (by omega : a<a+b+1),Nat.mod_eq_of_lt (by omega : b<a+b+1)] at he

theorem agreeUnique119 {u v : ℕ} {X Y : FamilyUnique119 u v} {i j : Fin 3}
    (hP : 0<pool114 u v) (hs : sameUnique119 X Y i j)
    (M : ℕ) (hm : 0<M)
    (h : ∀ q : ℕ, q∣M → (q ∈ X.S i ↔ q ∈ Y.S j)) :
    valUnique119 X M i ≡ valUnique119 Y M j [MOD M] := by
  let P := pool114 u v
  let w (T : FamilyUnique119 u v) (r : Fin 3) := valUnique119 T M r
  have ht := Nat.totient_pos.mpr hm
  have rep (T : FamilyUnique119 u v) (r : Fin 3) :
      ∏ q ∈ P.primeFactors, q^((w T r).factorization q) = w T r := by
    have hh := supportUnique119 T M r
    have hf := Nat.factorization_prod_pow_eq_self hh.1.ne'
    unfold Finsupp.prod at hf
    rw [Nat.support_factorization] at hf
    apply Eq.trans _ hf
    symm
    apply Finset.prod_subset
    · intro p hp
      obtain ⟨hp',hpd,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp',hh.2 _ hp' hpd,hP.ne'⟩
    intro p hp hp'
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hn : ¬p∣w T r := fun hd => hp' (Nat.mem_primeFactors.mpr ⟨hpp,hd,hh.1.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hn];rfl
  have aux (q : ℕ) (hq : q ∈ P.primeFactors) :
      q^((w X i).factorization q) ≡ q^((w Y j).factorization q) [MOD M] := by
    have hp := (Nat.mem_primeFactors.mp hq).1
    have he := ((sigValUnique119 X hm ht (dvd_refl _) i q).trans
      (hs _ ht q hq)).trans (sigValUnique119 Y hm ht (dvd_refl _) j q).symm
    by_cases hqM : q∣M
    · by_cases hx : q ∈ X.S i
      · have hy := (h q hqM).mp hx
        have hle := Nat.le_mul_of_pos_right M ht
        apply powerProfile118 hp hm _ _ he
        · rw [valFactUnique119,if_pos hx];omega
        rw [valFactUnique119,if_pos hy];omega
      have hy : q ∉ Y.S j := fun hh => hx ((h q hqM).mpr hh)
      unfold w
      rw [orderUnique119 hs hq hx hy M]
    have hc := hp.coprime_iff_not_dvd.mpr hqM
    have per (a : ℕ) : q^a ≡ q^(a%M.totient) [MOD M] := by
      have hh := ((Nat.ModEq.pow_totient hc).pow (a/M.totient)).mul_left (q^(a%M.totient))
      rwa [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at hh
    exact (per _).trans (by rw [show (w X i).factorization q % M.totient =
      (w Y j).factorization q % M.totient from he];exact (per _).symm)
  have hh (s : Finset ℕ) (hsub : s⊆P.primeFactors) :
      (∏ q ∈ s, q^((w X i).factorization q)) ≡
      (∏ q ∈ s, q^((w Y j).factorization q)) [MOD M] := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty];exact Nat.ModEq.rfl
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps,Finset.prod_insert hps]
      exact (aux p (hsub (Finset.mem_insert_self _ _))).mul
        (ih fun q hq => hsub (Finset.mem_insert_of_mem hq))
  have H := hh _ (Finset.Subset.refl _)
  rw [rep,rep] at H
  exact H

end Stage119
