import ModelFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem cycleLock117 (k : ℕ) :
    (33554435^3)^(k%23) ≡ (33554435^3)^k [MOD 6533] := by
  have hp : (33554435^3)^23 ≡ 1 [MOD 6533] := by decide
  have hh := (hp.pow (k/23)).mul_left ((33554435^3)^(k%23))
  rw [←pow_mul (33554435^3) 23,←pow_add,Nat.mod_add_div,one_pow,mul_one] at hh
  exact hh.symm

theorem cycleCenter117 (k : ℕ) : 2^(k%138) ≡ 2^k [MOD 6533] := by
  have hp : 2^138 ≡ 1 [MOD 6533] := by decide
  have hh := (hp.pow (k/138)).mul_left (2^(k%138))
  rw [←pow_mul 2 138,←pow_add,Nat.mod_add_div,one_pow,mul_one] at hh
  exact hh.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem tableLock117 (i : Fin 23) (j : Fin 138)
    (h : relationPair116 16777217 1 6533 ((33554435^3)^i.val) (2^j.val)) :
    i.val=0 ∧ j.val=0 := by
  revert i j
  decide

end Stage117
