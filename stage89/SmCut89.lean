import SmProduct89

namespace Stage89
open Cubic850 Real
set_option maxHeartbeats 1500000

/-- The projections of the bounded-prime branch to (b,u) and d.
    The estimate on d is valid also for t < 300. -/
theorem smCut89 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) :
    b*u < 26460 ∧ u < 4410 ∧ d < 6800000000000 ∧
    (12 ≤ b → b*u < 9450) ∧ (18 ≤ b → b*u < 7560) ∧
    (30 ≤ b → b*u < 6300) ∧ (60 ≤ b → b*u < 5670) := by
  obtain ⟨hw,_,ht,_,_,_⟩ := smallBounds89 h hca hmax
  have hb : 6 ≤ b := by
    obtain ⟨_,_,_,_,_,_,h6,hb,_⟩ := h
    exact Nat.le_of_dvd hb h6
  have hbu : b*u < 26460 := by
    exact_mod_cast (show (b:ℝ)*u < 26460 by linarith only [smProduct6_89 h hca hmax hb,hw])
  have hu : u < 4410 := by
    have := Nat.mul_le_mul_right u hb
    omega
  refine ⟨hbu,hu,?_,?_,?_,?_,?_⟩
  · have hP : 1 ≤ log p := by
      obtain ⟨_,_,_,hP,_⟩ := smInput89 h hca hmax
      linarith only [hP]
    have hlogP : log p ≤ 36 := by
      have hp : 0 < p := h.1.pos
      have he := log_le_log (by exact_mod_cast hp : (0:ℝ)<p)
        (by exact_mod_cast hmax : (p:ℝ)≤3^32)
      rw [Real.log_pow] at he
      push_cast at he
      linarith only [he,Cubic850.Dir23.logThree.2]
    have hd0 : (0:ℝ)<d := by
      have hd : 5≤d := h.2.2.2.2.2.2.2.2.1
      exact_mod_cast (show 0<d by omega)
    have hraw := variableRaw89 h hca (le_max_left t 300) (le_max_right t 300) hP
    let Y := max 29 (log ((d:ℝ)*log p))
    change (d:ℝ)<25*Y^2*(u:ℝ)*(max t 300:ℕ) at hraw
    have hprod : (u:ℝ)*(max t 300:ℕ) ≤ 4410*40320 :=
      mul_le_mul (by exact_mod_cast hu.le)
        (by exact_mod_cast (show max t 300≤40320 by omega)) (by positivity) (by norm_num)
    have hh : (d:ℝ)<4445280000*Y^2 := by
      linarith only [hraw,mul_le_mul_of_nonneg_left hprod (sq_nonneg Y)]
    have hY : Y<39 := smLog89 hP hlogP hd0
      (by change (d:ℝ)<500000000000*Y^2; linarith only [hh,sq_nonneg Y])
    have hY2 := pow_le_pow_left₀
      (show 0 ≤ Y from (by norm_num : (0:ℝ)≤29).trans (le_max_left _ _)) hY.le 2
    exact_mod_cast (show (d:ℝ)<6800000000000 by linarith only [hh,hY2])
  · intro hb'
    exact_mod_cast (show (b:ℝ)*u < 9450 by linarith only [smProduct12_89 h hca hmax hb',hw])
  · intro hb'
    exact_mod_cast (show (b:ℝ)*u < 7560 by linarith only [smProduct18_89 h hca hmax hb',hw])
  · intro hb'
    exact_mod_cast (show (b:ℝ)*u < 6300 by linarith only [smProduct30_89 h hca hmax hb',hw])
  · intro hb'
    exact_mod_cast (show (b:ℝ)*u < 5670 by linarith only [smProduct60_89 h hca hmax hb',hw])

end Stage89
#print axioms Stage89.smCut89
