import Eliminate116
import Values116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- If one witness is small, every witness is small at sufficient depth. -/
theorem boundRows116 {u v A k z i L : ℕ} {n : ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hk : 0<k)
    (hn : ∀ j : ℕ, j≤2 → supported114 (base114 u v j) (n j) ∧
      n j ≡ target114 z u v j [MOD A^k])
    (hi : i≤2) (hl : n i≤L) (hb : rowBound116 u v (v*L)<2^k)
    (j : ℕ) (hj : j≤2) : n j ≤ rowBound116 u v (v*L) := by
  by_cases hij : i=j
  · subst j
    apply hl.trans
    unfold rowBound116
    have := Nat.le_mul_of_pos_left L hv
    omega
  let m := (n j).gcd (A^k)
  have hmk : m∣A^k := Nat.gcd_dvd_right _ _
  have huA : u∣A^k := by
    refine dvd_trans ?_ (hd.trans (dvd_pow_self _ hk.ne'))
    unfold pool114
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hjz : m∣poly112 z u v j := by
    apply ((valueEq116 (hn j hj).2).dvd_iff hmk).mp
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hle := limit116 hu hv hne (valueUnit116 hc huA (hn i hi).2) (valueLe116 hv hl)
    hi hj hij ((valueEq116 (hn i hi).2).of_dvd hmk) hjz
  have he := smallGcd116 ha ((baseDvd114 _ _ j).trans hd) (hn j hj).1 (hle.trans_lt hb)
  rwa [show m=n j from Nat.gcd_eq_left he] at hle

end Stage116
