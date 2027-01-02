import FixedUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem sameExpUnique119 {u v : ℕ} {X Y : FamilyUnique119 u v}
    (hs : X.S=Y.S)
    (ha : ∀ i : Fin 3, X.c i*X.d i=Y.c i*Y.d i)
    (L : ℕ) (hl : 0<L) (i : Fin 3) (q : ℕ) (hq : q ∈ X.S i)
    (he : sigUnique119 X L i q ≡ sigUnique119 Y L i q [MOD L]) :
    X.E L i q=Y.E L i q := by
  unfold sigUnique119 at he
  rw [ha i,←hs,if_pos hq,if_pos hq] at he
  have hh := Nat.ModEq.add_left_cancel' _ he
  unfold Nat.ModEq at hh
  rwa [Nat.mod_eq_of_lt ((X.seed.2.2.1 i q).1 _ hl),
    Nat.mod_eq_of_lt ((Y.seed.2.2.1 i q).1 _ hl)] at hh

/-- If the finite coefficients are fixed, equality of all exponent
coordinates follows directly from the product identity. -/
theorem exponentsUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hP : 0<pool114 u v) (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) (hs : X.S=Y.S)
    (ha : ∀ i : Fin 3, X.c i*X.d i=Y.c i*Y.d i) :
    ∀ L : ℕ, 0<L → ∀ i : Fin 3, ∀ q ∈ X.S i, X.E L i q=Y.E L i q := by
  intro L hl i q hq
  have hqp := locateUnique119 X hP i hq
  have hh (j : Fin 3) (hne : i≠j) : sigUnique119 X L j q = sigUnique119 Y L j q := by
    have hn : q ∉ X.S j := fun h =>
      hne (X.seed.2.1 i j q (Nat.mem_primeFactors.mp hqp).1 (Or.inl hq) (Or.inl h))
    unfold sigUnique119
    rw [ha j,←hs,if_neg hn,if_neg hn]
  apply sameExpUnique119 hs ha L hl i q hq
  have ht := totalsUnique119 hd hw hc L hl q hqp
  unfold sumUnique119 at ht
  fin_cases i
  · rw [hh 2 (by decide)] at ht
    exact Nat.ModEq.add_right_cancel' _ ht
  · exact centralUnique119 hd hw hc L hl q hqp
  rw [hh 0 (by decide)] at ht
  exact Nat.ModEq.add_left_cancel' _ ht

theorem valuesUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hP : 0<pool114 u v) (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) (hs : X.S=Y.S)
    (ha : ∀ i : Fin 3, X.c i*X.d i=Y.c i*Y.d i) :
    ∀ M : ℕ, 0<M → ∀ i : Fin 3, valUnique119 X M i=valUnique119 Y M i := by
  intro M hm i
  unfold valUnique119 valueProfile118 evalProfile118
  rw [ha i,←hs]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  rw [exponentsUnique119 hP hd hw hc hs ha _ (Nat.totient_pos.mpr hm) i q hq]

end Stage119
