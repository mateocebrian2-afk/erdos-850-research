import Saturate116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def value116 (z u v i n : ℕ) := (poly112 z u v i).gcd v * n

theorem valueEq116 {u v i n z M : ℕ} (ht : n ≡ target114 z u v i [MOD M]) :
    value116 z u v i n ≡ poly112 z u v i [MOD M] := by
  have hh := ht.mul_left ((poly112 z u v i).gcd v)
  unfold target114 at hh
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh

theorem valueUnit116 {u v i n z M : ℕ} (hc : u.Coprime v) (hd : u∣M)
    (ht : n ≡ target114 z u v i [MOD M]) : u.Coprime (value116 z u v i n) := by
  have h := (valueEq116 ht).of_dvd hd
  have h' : poly112 z u v i ≡ v [MOD u] := by
    unfold poly112
    split_ifs <;> simp [Nat.ModEq,Nat.add_mod]
  exact Nat.Coprime.symm ((h.trans h').gcd_eq.trans hc.symm.gcd_eq_one)

theorem valueLe116 {u v i n z L : ℕ} (hv : 0<v) (hn : n≤L) :
    value116 z u v i n ≤ v*L := by
  exact Nat.mul_le_mul (Nat.gcd_le_right _ hv) hn

theorem values116 {u v M z : ℕ} (hm : 0<M) (hd : pool114 u v∣M)
    (hl : layer114 u v M z) :
    ∃ n : ℕ → ℕ, ∀ i : ℕ, i≤2 →
      supported114 (base114 u v i) (n i) ∧ n i ≡ target114 z u v i [MOD M] := by
  have hh (i : ℕ) : ∃ n : ℕ, i≤2 →
      supported114 (base114 u v i) n ∧ n ≡ target114 z u v i [MOD M] := by
    by_cases hi : i≤2
    · obtain ⟨n,h⟩ := (exactScreen114 hm
        (fun _ _ hp => hp.trans ((baseDvd114 _ _ i).trans hd))).mp (hl.2.1 i hi).1
      exact ⟨n,fun _ => h⟩
    exact ⟨1,fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice hh

end Stage116
