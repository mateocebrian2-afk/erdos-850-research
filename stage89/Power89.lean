import InvBase89

namespace Stage89
open Real
set_option maxHeartbeats 2000000

/-- A single check at n controls the entire tail of the exponential. -/
theorem power89 {n k : ℕ} {A C L : ℝ} (hn : (n:ℝ) ≤ L) (hk : 0 < k)
    (hc : (k:ℝ) ≤ (n:ℝ)+C) (ha : 0 ≤ A)
    (h : A*((n:ℝ)+C)^k < 2.71828^n) : A*(L+C)^k < exp L := by
  let v := (L-n)/k
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hv : 0 ≤ v := div_nonneg (by linarith) hk'.le
  have he : (k:ℝ)*v = L-n := mul_div_cancel₀ _ hk'.ne'
  have hu : L+C ≤ ((n:ℝ)+C)*exp v := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp v)
      (by linarith only [hk',hc] : 0 ≤ (n:ℝ)+C)
    linarith only [this,he,mul_le_mul_of_nonneg_right hc hv]
  have hbase : 2.71828^n ≤ exp (n:ℝ) := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828)
      (by linarith only [exp_one_gt_d9] : (2.71828:ℝ) ≤ exp 1) n
    rwa [←Real.exp_nat_mul,mul_one] at h'
  calc
    _ ≤ A*(((n:ℝ)+C)*exp v)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hu k) ha
    _ = (A*((n:ℝ)+C)^k)*(exp v)^k := by rw [mul_pow,mul_assoc]
    _ < exp (n:ℝ)*(exp v)^k := mul_lt_mul_of_pos_right (h.trans_le hbase) (by positivity)
    _ = exp L := by rw [←Real.exp_nat_mul,←Real.exp_add,he]; congr 1;ring

theorem cost89 {d u : ℕ} (hd : 0 < d) (hu : (u:ℝ) ≤ (log d+4)^2)
    (h : 54 ≤ log d) : 2100000000*(⌈log d⌉₊:ℝ)^6*u ≤ d := by
  have hcap : (⌈log d⌉₊:ℝ) ≤ log d+4 := by
    linarith only [Nat.ceil_lt_add_one (by linarith : 0 ≤ log d)]
  have he := power89 (n:=54) (k:=8) (C:=4) (A:=2100000000) (L:=log d)
    (by simpa using h) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [exp_log (by positivity : 0 < (d:ℝ))] at he
  calc
    _ ≤ 2100000000*(log d+4)^6*(log d+4)^2 := by gcongr
    _ = 2100000000*(log d+4)^8 := by ring
    _ ≤ _ := he.le

theorem fixedCost89 {d u n U : ℕ} (hd : 0 < d) (hu : u ≤ U) (hn : 46 ≤ n)
    (h : (n:ℝ) ≤ log d) (htest : (2100000000:ℝ)*U*((n:ℝ)+1)^6 < 2.71828^n) :
    2100000000*(⌈log d⌉₊:ℝ)^6*u ≤ d := by
  have hn' : 46 ≤ (n:ℝ) := by exact_mod_cast hn
  have hcap := (Nat.ceil_lt_add_one (by linarith : 0 ≤ log d)).le
  have he := power89 h (by decide : 0 < 6) (by push_cast;linarith) (by positivity) htest
  rw [exp_log (by positivity : 0 < (d:ℝ))] at he
  calc
    _ ≤ 2100000000*(log d+1)^6*U := by gcongr
    _ = 2100000000*U*(log d+1)^6 := by ring
    _ ≤ _ := he.le

end Stage89
#print axioms Stage89.power89
#print axioms Stage89.cost89
