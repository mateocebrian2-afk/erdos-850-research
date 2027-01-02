import Simple116

/-! One exterior prime at arbitrary precision. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 4096

theorem totPair116 : (pool114 16777217 1).totient=3718863383598301446144 := by
  rw [show pool114 16777217 1=2^24*5*97*257*673*6710887 by decide]
  rw [Nat.totient_mul (by decide),Nat.totient_mul (by decide),
    Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_mul (by decide)]
  rw [Nat.totient_prime_pow Nat.prime_two (by decide : 0<24),
    Nat.totient_prime (by norm_num : Nat.Prime 5),Nat.totient_prime (by norm_num : Nat.Prime 97),
    Nat.totient_prime (by norm_num : Nat.Prime 257),Nat.totient_prime (by norm_num : Nat.Prime 673),
    Nat.totient_prime (by norm_num : Nat.Prime 6710887)]
  decide

end Stage116
