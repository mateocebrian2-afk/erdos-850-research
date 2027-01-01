import Wide89

namespace Stage89
open Real Cubic850 Stage77 Stage78 Stage79 Stage80
set_option maxHeartbeats 2400000

def budget89 (u : ℕ) : ℕ :=
  if u ≤ 10 then 12095 else
  if u ≤ 24 then 12574 else
  if u ≤ 58 then 13062 else
  if u ≤ 140 then 13560 else
  if u ≤ 339 then 14067 else
  if u ≤ 823 then 14583 else
  if u ≤ 1999 then 15108 else
  15643

theorem range89 (u : ℕ) : 12095 ≤ budget89 u ∧ budget89 u ≤ 15643 := by
  unfold budget89
  split_ifs <;> omega

/-- Select a smaller height threshold for smaller u. -/
theorem budgetLarge89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : 12 ≤ b) :
    b*u < budget89 u := by
  obtain ⟨w,_,_,he,_⟩ := window77 H hpmin hca
  have hp0 : 0 < log p := by linarith only [primeLog79 hpmin]
  have hpu := productTwelve79 H hpmin hca hb
  have hprod : (b:ℝ)*u < 4.65*w := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [hpu,he]
  have step {U n N : ℕ} (hu : u ≤ U) (hn : 46 ≤ n)
      (htest : (2100000000:ℝ)*U*((n:ℝ)+1)^6 < 2.71828^n)
      (hcut : 4.65*((n:ℝ)+4)^2 ≤ N) : b*u < N := by
    have hh := fixed89 H hpmin hca hu hn htest
    have hw := cap89 H hpmin hca he (by exact_mod_cast hn) hh
    exact_mod_cast (show (b:ℝ)*u < N by linarith only [hprod,hw,hcut])
  unfold budget89
  split
  · rename_i h
    exact step h (by decide : 46 ≤ 47) (by norm_num) (by norm_num)
  split
  · rename_i h
    exact step h (by decide : 46 ≤ 48) (by norm_num) (by norm_num)
  split
  · rename_i h
    exact step h (by decide : 46 ≤ 49) (by norm_num) (by norm_num)
  split
  · rename_i h
    exact step h (by decide : 46 ≤ 50) (by norm_num) (by norm_num)
  split
  · rename_i h
    exact step h (by decide : 46 ≤ 51) (by norm_num) (by norm_num)
  split
  · rename_i h
    exact step h (by decide : 46 ≤ 52) (by norm_num) (by norm_num)
  split
  · rename_i h
    exact step h (by decide : 46 ≤ 53) (by norm_num) (by norm_num)
  exact (largeBox89 H hpmin hca).2.2.2.1 hb

theorem rounded89 {d : ℕ} (hd : 0 < d) (hl : log d < 54) :
    d < 283100000000000000000000 := by
  have he := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 54
  rw [←Real.exp_nat_mul] at he
  have h := (Real.log_lt_iff_lt_exp (by positivity : 0 < (d:ℝ))).mp hl
  norm_num at he
  exact_mod_cast (show (d:ℝ)<283100000000000000000000 by linarith only [he,h])

end Stage89
#print axioms Stage89.budgetLarge89
#print axioms Stage89.rounded89
