import Family113

/-! A simultaneous exclusion with no height cutoff, even though the
central square test and the reverse quadratic at 11 keep passing. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem contrast113 {p j u : ℕ} (hp : p.Prime) (hj : p=60521+146432*j)
    (hu : u=332865+805376*j) (hm : Squarefree (5201+12584*j)) :
    ¬ match113 u 1 ∧ 2*u+1=11*p ∧ u ≡ 65 [MOD 512] ∧ p ≡ 9 [MOD 16] ∧
    ∀ n B : ℕ, ∃ i : ℕ, B ≤ i ∧ (u-1)^(10*i) ≡ 1 [MOD u] ∧
      11^n ∣ ((u-1)^(10*i))^2+u*((u-1)^(10*i)+1) := by
  refine ⟨?_,by omega,by unfold Nat.ModEq;omega,by unfold Nat.ModEq;omega,?_⟩
  · rw [show u=40001+73216*(4+11*j) by omega]
    apply progression113 hp (by omega)
    rw [show 625+1144*(4+11*j)=5201+12584*j by omega]
    exact hm
  exact persist113 (by unfold Nat.ModEq;omega)

end Stage113
