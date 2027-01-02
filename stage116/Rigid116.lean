import Recover116
import BoundRows116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def span116 (u v L : ℕ) := 2*(v*rowBound116 u v (v*L))

def precision116 (u v L : ℕ) :=
  Nat.log 2 (rowBound116 u v (v*L) + height116 u (span116 u v L)) + 1

/-- Rigidity from one small supported representative, of any of the three rows. -/
theorem rigid116 {u v A k z i L : ℕ} {n : ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hk : precision116 u v L + 2 ≤ k)
    (hl : layer114 u v (A^k) z)
    (hn : ∀ j : ℕ, j≤2 → supported114 (base114 u v j) (n j) ∧
      n j ≡ target114 z u v j [MOD A^k])
    (hi : i≤2) (hs : n i≤L) :
    ∃ x : ℕ, x≤span116 u v L ∧ candidate114 u v x (precision116 u v L) := by
  let r := precision116 u v L
  have hr : 0<r := Nat.succ_pos _
  have hrk : r≤k := le_trans (Nat.le_add_right _ _) hk
  have ht : rowBound116 u v (v*L)+height116 u (span116 u v L)<2^r :=
    Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have hb : rowBound116 u v (v*L)<2^k :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right _ _) ht)
      (Nat.pow_le_pow_right (by decide) hrk)
  have hn' := boundRows116 hu hv hc hne ha hd (hr.trans_le hrk) hn hi hs hb
  have hp := (poolSize114 hu hv hne).1
  have hl' := down116 (pow_pos (show 0<pool114 u v by omega) r) (dvd_pow_self _ hr.ne')
    ((pow_dvd_pow_of_dvd hd r).trans (pow_dvd_pow _ hrk)) (pow_pos ha k) hl
  have hdiv := centerDiv116 hd hk
  refine recover116 hu hv hne hr hl'
    ((valueEq116 (hn 0 (by decide)).2).of_dvd hdiv)
    ((valueEq116 (hn 2 (by decide)).2).of_dvd hdiv) ?_
    (lt_of_le_of_lt (Nat.le_add_left _ _) ht)
  unfold span116
  rw [two_mul]
  exact Nat.add_le_add (valueLe116 hv (hn' 0 (by decide))) (valueLe116 hv (hn' 2 (by decide)))

end Stage116
