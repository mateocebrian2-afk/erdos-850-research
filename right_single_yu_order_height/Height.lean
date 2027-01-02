import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFiveYu

theorem square_split (z : ℤ) : z^2-1=(z-1)*(z+1) := by ring

theorem pow_minus_one_dvd {g x : ℤ} (h : g∣x-1) (k : ℕ) :
    g∣x^k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := ih
    refine ⟨b*x+a,?_⟩
    rw [pow_succ]
    calc
      x^k*x-1=(x^k-1)*x+(x-1) := by ring
      _=g*(b*x+a) := by rw [hb,ha]; ring

theorem common_order_divides_center {g s t : ℤ}
    (hs : g∣s-1) (ht : g∣t-1) (k l : ℕ) :
    g∣s^k*t^l-1 := by
  obtain ⟨a,ha⟩ := pow_minus_one_dvd hs k
  obtain ⟨b,hb⟩ := pow_minus_one_dvd ht l
  refine ⟨a*t^l+b,?_⟩
  calc
    s^k*t^l-1=(s^k-1)*t^l+(t^l-1) := by ring
    _=g*(a*t^l+b) := by rw [ha,hb]; ring

-- The explicit Yu numerical bound is rounded up.
theorem yu_constant : (4:ℕ)*48^6*6*2 < 10^12 := by norm_num

-- Combine the real and 2-adic estimates (explicit analytical inputs).
theorem resultant_upper {R h v a E : ℝ}
    (hRh : 1<R*h)
    (hv : v<500000000000*R*h)
    (ha : a<15000000000000*R*h)
    (hE : E≤max (v+1) a) :
    E<20000000000000*R*h := by
  have h1 : v+1<20000000000000*R*h := by linarith
  have h2 : a<20000000000000*R*h := by linarith
  exact lt_of_le_of_lt hE (max_lt h1 h2)

-- Compare E lower (two exact orders) to E upper.
theorem compare_orders {R E F h : ℝ}
    (hR : 0<R) (hF : 0<F)
    (hlo : R^2<4*F*E)
    (hup : E<20000000000000*R*h) :
    R<80000000000000*F*h := by
  have hm := mul_lt_mul_of_pos_left hup
      (show 0<4*F by positivity)
  have hp : R*R < R*(80000000000000*F*h) := by nlinarith
  exact (mul_lt_mul_left hR).mp hp

theorem height_cascade {R H F h : ℝ}
    (hR : 0<R) (hh : 0<h) (hF : 0<F)
    (hup : R<80000000000000*F*h)
    (hH : H<15000000000000*R^2*h) :
    H< (10:ℝ)^41*F^2*h^3 := by
  have hB : 0<80000000000000*F*h := by positivity
  have hsq : R^2<(80000000000000*F*h)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hup) (show 0<80000000000000*F*h+R by positivity)]
  have hm := mul_lt_mul_of_pos_right hsq
    (show 0<15000000000000*h by positivity)
  have hpos : 0 < F^2*h^3 := by positivity
  norm_num
  nlinarith

-- F = common order times squared sign-subgroup order, S=1+log F.
-- The logarithmic comparison h < 118*S+3*(y-1) is a written input.
theorem generic_cutoff {H F S y h : ℝ}
    (hF : 0<F) (hS : 1≤S) (hy : 1≤y) (hh : 0<h)
    (heq : H=(10:ℝ)^48*F^2*S^3*y^3)
    (hlog : h<118*S+3*(y-1))
    (hH : H<(10:ℝ)^41*F^2*h^3) : False := by
  have hle : h≤118*S*y := by
    nlinarith [mul_nonneg (show 0≤118*S-3 by linarith)
      (show 0≤y-1 by linarith)]
  have hp : h^3≤(118*S*y)^3 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0≤(10:ℝ)^41*F^2 by positivity)
  have hpos : 0<F^2*S^3*y^3 := by positivity
  have hconst : (10:ℝ)^41*118^3<(10:ℝ)^48 := by norm_num
  have hstrict := mul_lt_mul_of_pos_right hconst hpos
  have hk : H<H := calc
    H < (10:ℝ)^41*F^2*h^3 := hH
    _ ≤ (10:ℝ)^41*F^2*(118*S*y)^3 := hm
    _ = ((10:ℝ)^41*118^3)*(F^2*S^3*y^3) := by ring
    _ < (10:ℝ)^48*(F^2*S^3*y^3) := hstrict
    _ = H := by rw [heq]; ring
  exact (lt_irrefl H) hk

theorem special_compare {R E g h : ℝ}
    (hR : 0<R) (hg : 0<g) (hg3 : g≤3) (hh : 0<h)
    (hlo : R^2<144*g*E)
    (hup : E<20000000000000*R*h) :
    R<9000000000000000*h := by
  have hm := mul_lt_mul_of_pos_left hup
    (show 0<144*g by positivity)
  have hq : R*R<R*(2880000000000000*g*h) := by nlinarith
  have hq2 := (mul_lt_mul_left hR).mp hq
  have hmul := mul_le_mul_of_nonneg_right hg3 hh.le
  nlinarith

theorem special_cascade {R H h : ℝ} (hR : 0<R) (hh : 0<h)
    (hRup : R<9000000000000000*h)
    (hH : H<15000000000000*R^2*h) :
    H<2000000000000000000000000000000000000000000000*h^3 := by
  have hsq : R^2<(9000000000000000*h)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hRup)
      (show 0<9000000000000000*h+R by positivity)]
  have hm := mul_lt_mul_of_pos_right hsq
    (show 0<15000000000000*h by positivity)
  have hp : 0<h^3 := by positivity
  nlinarith

theorem special_cutoff {H h y : ℝ} (hy : 1≤y) (hh : 0<h)
    (heq : H=(10:ℝ)^52*y^3)
    (hlog : h<127+3*(y-1))
    (hH : H<2000000000000000000000000000000000000000000000*h^3) : False := by
  have hle : h≤127*y := by linarith
  have hp : h^3≤(127*y)^3 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp
    (show (0:ℝ)≤2000000000000000000000000000000000000000000000 by norm_num)
  have hpos : 0<y^3 := by positivity
  norm_num at heq hm
  nlinarith

theorem generic_constant : (10:ℕ)^41*118^3<10^48 := by norm_num
theorem special_constant : (2:ℕ)*10^45*127^3<10^52 := by norm_num

#print axioms square_split
#print axioms pow_minus_one_dvd
#print axioms common_order_divides_center
#print axioms yu_constant
#print axioms resultant_upper
#print axioms compare_orders
#print axioms height_cascade
#print axioms generic_cutoff
#print axioms special_compare
#print axioms special_cascade
#print axioms special_cutoff
#print axioms generic_constant
#print axioms special_constant
end ExternalFiveYu
