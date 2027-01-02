import PatchPair116
import TotPair116
import ForcePair116

/-! Any sixth power of the chosen base at 6533 can be prescribed
while maintaining the original power modulo the entire pool power. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

theorem neutralPair116 {n i b : ℕ} (hh : 0 < n) (hi : b^i ≡ 1 [MOD 97])
    (hb : b=5 ∨ b=2 ∨ b=6710887) (hbig : 24*n ≤ i) (j : ℕ) :
    ∃ k : ℕ, 0 < k ∧ b^k ≡ b^i [MOD (pool114 16777217 1)^n] ∧
      b^k ≡ (b^6)^j [MOD 6533] := by
  have hd := sixthPair116 (by omega : b=2 ∨ b=5 ∨ b=6710887) hi
  have hord : b^(6*23) ≡ 1 [MOD 6533] := by rcases hb with rfl|rfl|rfl <;> decide
  have hφ : (pool114 16777217 1).totient.Coprime 23 := by rw [totPair116];decide
  have hs : ∃ r s : ℕ, r ≤ 24 ∧ pool114 16777217 1=b^r*s ∧ b.Coprime s := by
    rcases hb with rfl|rfl|rfl
    · exact ⟨1,2^24*16777217*6710887,by decide⟩
    · exact ⟨24,16777217*33554435,by decide⟩
    exact ⟨1,2^24*16777217*5,by decide⟩
  obtain ⟨r,s,hr,hprod,hunit⟩ := hs
  exact patchPair116 (by decide : 0 < pool114 16777217 1) (by decide : 0 < 6)
    (by decide : 0 < 23) hprod hunit (by decide) hφ hord hd (by omega)
    ((Nat.mul_le_mul_right n hr).trans hbig) j

end Stage116
