import Budget89
import Direct89
import SmCut89

namespace Stage89
open Real Cubic850 Stage77 Stage78 Stage79 Stage80
set_option maxHeartbeats 2400000

private theorem shortLog89 {d : ℕ} (hd : 0 < d) (hd' : d < 5092) : log d < 54 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [exp_one_gt_d9] : (2:ℝ) ≤ exp 1) 54
  rw [←Real.exp_nat_mul] at he
  apply (Real.log_lt_iff_lt_exp (by positivity : 0 < (d:ℝ))).mpr
  norm_num at he
  linarith only [he,show (d:ℝ)<5092 by exact_mod_cast hd']

/-- A common finite projection. The hypothesis on u is only u ≥ 9, in
    addition to the oddness and remaining assumptions of Family850. -/
theorem box89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b < d) (hu : 9 ≤ u) :
    b ≤ 498 ∧ u < 4410 ∧ b*u < 26460 ∧
    (12 ≤ b → b*u < budget89 u) ∧ log d < 54 ∧ d < 283100000000000000000000 := by
  obtain ⟨_,_,_,_,_,_,h6,hb,hd,_⟩ := id H
  have hb6 := Nat.le_of_dvd hb h6
  suffices hh : b < 500 ∧ b*u < 26460 ∧ (12 ≤ b → b*u < budget89 u) ∧ log d < 54 by
    obtain ⟨h1,h2,h3,h4⟩ := hh
    have := Nat.mul_le_mul_right u hb6
    exact ⟨by omega,by omega,h2,h3,h4,rounded89 (by omega) h4⟩
  rcases le_or_gt a c with hac|hca
  · obtain ⟨hb',hd',_,hu'⟩ := direct89 H hbd hac
    have := (range89 u).1
    exact ⟨by omega,by omega,fun _ => by omega,shortLog89 (by omega) hd'⟩
  rcases le_or_gt p 970000000000000 with hmax|hpmin
  · have hsmall := hmax.trans (by decide : 970000000000000 ≤ 3^32)
    obtain ⟨h,_,_,hp,_⟩ := smCut89 H hca hsmall
    have := (range89 u).1
    exact ⟨(smallWide89 H hca hsmall).trans (by decide),h,fun hl => (hp hl).trans_le
      (by omega),(smallDegree89 H hca hmax).trans (by norm_num)⟩
  obtain ⟨hl,_,hbu,_⟩ := largeBox89 H hpmin hca
  exact ⟨wide89 H hpmin hca hu,by omega,budgetLarge89 H hpmin hca,hl⟩

end Stage89
#print axioms Stage89.box89
