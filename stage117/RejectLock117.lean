import TableLock117
import SupportLock117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem rejectLock117 {x : ℕ}
    (hc : ∃ j : ℕ, 2^j ≡ poly112 x 16777217 1 1 [MOD 6533])
    (he : ∀ i : ℕ, i=0 ∨ i=2 → ∃ k : ℕ, (33554435^3)^k ≡ poly112 x 16777217 1 i [MOD 6533]) :
    False := by
  obtain ⟨j,hj⟩ := hc
  have H (i : ℕ) (hi : i=0 ∨ i=2) :
      poly112 x 16777217 1 i ≡ 1 [MOD 6533] ∧ poly112 x 16777217 1 1 ≡ 1 [MOD 6533] := by
    obtain ⟨k,hk⟩ := he i hi
    have ha := (cycleLock117 k).trans hk
    have hb := (cycleCenter117 j).trans hj
    have hf := tableLock117 ⟨_,Nat.mod_lt k (by decide)⟩ ⟨_,Nat.mod_lt j (by decide)⟩
      (edgePair116 hi ha hb)
    change k%23=0 ∧ j%138=0 at hf
    exact ⟨by simpa only [hf.1,pow_zero] using ha.symm,
      by simpa only [hf.2,pow_zero] using hb.symm⟩
  apply (by decide : ¬6533∣2*16777217)
  apply second115 (x:=x) (v:=1)
  intro i hi
  by_cases h : i=1
  · subst i;exact (H 0 (Or.inl rfl)).2
  exact (H i (by omega)).1

end Stage117
