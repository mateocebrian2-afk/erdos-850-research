import EdgePair116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem failPair116 {M x : ℕ} (hm : 0<M) (hd : pool114 16777217 1∣M)
    (he : 6533∣M) : ¬layer114 16777217 1 M x := by
  intro hl
  obtain ⟨q,j,hq,hj⟩ := forcePair116 hm hd he hl 1 (by decide)
  change q=2 at hq
  subst q
  have hc := (cyclePair116 (by decide : 2=5 ∨ 2=2 ∨ 2=6710887) j).trans hj
  have H (i : ℕ) (hi : i=0 ∨ i=2) :
      poly112 x 16777217 1 i ≡ 1 [MOD 6533] ∧ poly112 x 16777217 1 1 ≡ 1 [MOD 6533] := by
    obtain ⟨b,k,hb,hk⟩ := forcePair116 hm hd he hl i (by omega)
    rw [if_neg (by omega : i≠1)] at hb
    have ha := (cyclePair116 (by omega : b=5 ∨ b=2 ∨ b=6710887) k).trans hk
    have hf := testPair116 hb ⟨_,Nat.mod_lt k (by decide)⟩ ⟨_,Nat.mod_lt j (by decide)⟩
      (edgePair116 hi ha hc)
    change k%23=0 ∧ j%23=0 at hf
    exact ⟨by simpa only [hf.1,pow_zero] using ha.symm,
      by simpa only [hf.2,pow_zero] using hc.symm⟩
  apply (by decide : ¬6533∣2*16777217)
  apply second115 (x:=x) (v:=1)
  intro i hi
  by_cases h : i=1
  · subst i;exact (H 0 (Or.inl rfl)).2
  exact (H i (by omega)).1

end Stage116
