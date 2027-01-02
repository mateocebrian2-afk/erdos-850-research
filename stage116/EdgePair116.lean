import ForcePair116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def relationPair116 (u v m a b : ℕ) :=
  a^2+b^2+u*b+u*v ≡ 2*u*a+2*a*b [MOD m]

instance (u v m a b : ℕ) : Decidable (relationPair116 u v m a b) := by
  unfold relationPair116 Nat.ModEq
  infer_instance

theorem edgePair116 {u v m x a b i : ℕ} (hi : i=0 ∨ i=2)
    (ha : a ≡ poly112 x u v i [MOD m]) (hb : b ≡ poly112 x u v 1 [MOD m]) :
    relationPair116 u v m a b := by
  apply ((((ha.pow 2).add (hb.pow 2)).add (hb.mul_left u)).add_right (u*v)).trans
  apply Nat.ModEq.trans _ (((ha.mul_left (2*u)).add ((ha.mul_left 2).mul hb)).symm)
  unfold Nat.ModEq
  apply congrArg (fun t : ℕ => t%m)
  rcases hi with rfl|rfl <;> norm_num [poly112] <;> ring

theorem cyclePair116 {b : ℕ} (hb : b=5 ∨ b=2 ∨ b=6710887) (k : ℕ) :
    (b^6)^(k%23) ≡ (b^6)^k [MOD 6533] := by
  have hp : (b^6)^23 ≡ 1 [MOD 6533] := by rcases hb with rfl|rfl|rfl <;> decide
  have hh := (hp.pow (k/23)).mul_left ((b^6)^(k%23))
  rw [←pow_mul (b^6) 23,←pow_add,Nat.mod_add_div,one_pow,mul_one] at hh
  exact hh.symm

set_option maxHeartbeats 6000000 in
theorem testPair116 {b : ℕ} (hb : b=5 ∨ b=6710887) (i j : Fin 23)
    (h : relationPair116 16777217 1 6533 ((b^6)^i.val) ((2^6)^j.val)) :
    i.val=0 ∧ j.val=0 := by
  revert i j
  rcases hb with rfl|rfl <;> decide

end Stage116
