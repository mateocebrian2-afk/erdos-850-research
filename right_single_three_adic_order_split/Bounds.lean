import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFiveThreeAdic

theorem yu3_constant : (48:ℕ)^6*6*2*3<10^12 := by norm_num

theorem common_order_divides_a {g v a E : ℤ}
    (hv : g∣3*v) (hE : g∣E)
    (h : E=v+1-a ∨ E=a-v-1) :
    g∣3*(a-1) := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,hy⟩ := hE
  rcases h with h | h
  · refine ⟨x-3*y,?_⟩
    nlinarith
  · refine ⟨x+3*y,?_⟩
    nlinarith

theorem common_order_divides_a_sharp {g v a E : ℤ}
    (hv : g∣v) (hE : g∣E)
    (h : E=v+1-a ∨ E=a-v-1) :
    g∣a-1 := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,hy⟩ := hE
  rcases h with h | h
  · refine ⟨x-y,?_⟩
    nlinarith
  · refine ⟨x+y,?_⟩
    nlinarith

-- Combine the published analytic estimate for c with H/R and d/f.
theorem a_upper {H R h mu a : ℝ} (hR : 0<R) (hh : 1<h) (hmu : 1≤mu)
    (hH : H<(2000000000000*h+mu+1)*R)
    (ha : a*R≤H) :
    a<3000000000000*mu*h := by
  have hm := mul_le_mul_of_nonneg_right hmu (show 0≤h by linarith)
  have hn := mul_le_mul_of_nonneg_left (show 1≤h by linarith)
    (show 0≤mu by linarith)
  have hmid : 2000000000000*h+mu+1<3000000000000*mu*h := by
    nlinarith
  have hprod := mul_lt_mul_of_pos_right hmid hR
  have hfinal : a*R<(3000000000000*mu*h)*R := by linarith
  exact (mul_lt_mul_right hR).mp hfinal

theorem general_cascade {H R g N mu h : ℝ}
    (hR : 0<R) (hmu : 0<mu) (hN : 0<N) (hh : 0<h)
    (hg : g<9000000000000*mu*h)
    (hRup : R<80000000000000*g*N^2*h)
    (hH : H<3000000000000*mu*R*h) :
    H<3*(10:ℝ)^39*(mu*N)^2*h^3 := by
  have hg1 := mul_lt_mul_of_pos_right hg
    (show 0<80000000000000*N^2*h by positivity)
  have hR1 : R<720000000000000000000000000*mu*N^2*h^2 := by nlinarith
  have h2 := mul_lt_mul_of_pos_right hR1
    (show 0<3000000000000*mu*h by positivity)
  have hp : 0<(mu*N)^2*h^3 := by positivity
  norm_num
  nlinarith

theorem unit_fraction_cascade {H R g N h : ℝ}
    (hR : 0<R) (hN : 0<N) (hh : 0<h)
    (hg : g<3000000000000*h)
    (hRup : R<80000000000000*g*N^2*h)
    (hH : H<3000000000000*R*h) :
    H<(10:ℝ)^39*N^2*h^3 := by
  have hg1 := mul_lt_mul_of_pos_right hg
    (show 0<80000000000000*N^2*h by positivity)
  have hR1 : R<240000000000000000000000000*N^2*h^2 := by nlinarith
  have h2 := mul_lt_mul_of_pos_right hR1 (show 0<3000000000000*h by positivity)
  have hp : 0<N^2*h^3 := by positivity
  norm_num
  nlinarith

-- Generic logarithmic cutoff transfer. T = mu*N, S = 1+log T.
theorem general_cutoff {H T S y h : ℝ}
    (hT : 0<T) (hS : 1≤S) (hy : 1≤y) (hh : 0<h)
    (heq : H=(10:ℝ)^47*T^2*S^3*y^3)
    (hlog : h<115*S+3*(y-1))
    (hH : H<3*(10:ℝ)^39*T^2*h^3) : False := by
  have hle : h≤115*S*y := by
    nlinarith [mul_nonneg (show 0≤115*S-3 by linarith)
      (show 0≤y-1 by linarith)]
  have hp : h^3≤(115*S*y)^3 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0≤3*(10:ℝ)^39*T^2 by positivity)
  have hpos : 0<T^2*S^3*y^3 := by positivity
  have hconst : 3*(10:ℝ)^39*115^3<(10:ℝ)^47 := by norm_num
  have hstrict := mul_lt_mul_of_pos_right hconst hpos
  have hk : H<H := calc
    H < 3*(10:ℝ)^39*T^2*h^3 := hH
    _ ≤ 3*(10:ℝ)^39*T^2*(115*S*y)^3 := hm
    _ = (3*(10:ℝ)^39*115^3)*(T^2*S^3*y^3) := by ring
    _ < (10:ℝ)^47*(T^2*S^3*y^3) := hstrict
    _ = H := by rw [heq]; ring
  exact (lt_irrefl H) hk

theorem order_nine_cascade {H R g h : ℝ}
    (hR : 0<R) (hh : 0<h)
    (hg : g<3000000000000*h)
    (hRup : R<2880000000000000*g*h)
    (hH : H<3000000000000*R*h) :
    R<9000000000000000000000000000*h^2 ∧
    H<3*(10:ℝ)^40*h^3 := by
  have hm := mul_lt_mul_of_pos_right hg
    (show 0<2880000000000000*h by positivity)
  have hR9 : R<9000000000000000000000000000*h^2 := by
    nlinarith [sq_nonneg h]
  have h2 := mul_lt_mul_of_pos_right hR9 (show 0<3000000000000*h by positivity)
  have hp : 0<h^3 := by positivity
  constructor
  · exact hR9
  · norm_num
    nlinarith

theorem order_nine_cutoff {H h y : ℝ} (hy : 1≤y) (hh : 0<h)
    (heq : H=(10:ℝ)^47*y^3)
    (hlog : h<115+3*(y-1))
    (hH : H<3*(10:ℝ)^40*h^3) : False := by
  have hle : h≤115*y := by linarith
  have hp : h^3≤(115*y)^3 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp (show 0≤3*(10:ℝ)^40 by positivity)
  have hp3 : 0<y^3 := by positivity
  norm_num at heq hm
  nlinarith

theorem external_budget_a_one (b z : ℕ) (hb : 3≤b)
    (h : 3*b-2≤z+5) : 3*b≤z+7 := by omega

theorem external_budget_a_gt_one (j z : ℕ) (hj : 1≤j)
    (h : 2*j-1≤z+4) : 2*j≤z+5 := by omega

theorem external_budget_sharp (j z : ℕ)
    (h : 2*j+1≤z+4) : 2*j≤z+3 := by omega

theorem cutoff_constant_general : (3:ℕ)*10^39*115^3<10^47 := by norm_num
theorem cutoff_constant_unit : (10:ℕ)^39*113^3<10^46 := by norm_num
theorem cutoff_constant_order_nine : (3:ℕ)*10^40*115^3<10^47 := by norm_num

#print axioms yu3_constant
#print axioms common_order_divides_a
#print axioms common_order_divides_a_sharp
#print axioms a_upper
#print axioms general_cascade
#print axioms unit_fraction_cascade
#print axioms general_cutoff
#print axioms order_nine_cascade
#print axioms order_nine_cutoff
#print axioms external_budget_a_one
#print axioms external_budget_a_gt_one
#print axioms external_budget_sharp
#print axioms cutoff_constant_general
#print axioms cutoff_constant_unit
#print axioms cutoff_constant_order_nine
end ExternalFiveThreeAdic
