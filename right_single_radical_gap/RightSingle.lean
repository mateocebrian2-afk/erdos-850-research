import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightSingleRadicalGap

theorem b1_large_a (r D : ℤ) (hr : 5≤r)
    (hD : 4*r^2-1≤D) (hbound : 4*D≤(r-1)*(2*r-1)) : False := by
  nlinarith [sq_nonneg r]

theorem b1_a2 (r W D : ℤ) (hr : 5≤r) (hW : 2≤W)
    (hD : D=2*W*r-1) (hbound : 4*D≤(r-1)*(W-1)) : False := by
  have hp := mul_nonneg (show 0≤W-2 by omega) (show 0≤r-5 by omega)
  nlinarith

theorem mersenne16 : (2:ℕ)^16-1 = 3*5*17*257 := by decide
theorem mersenne6 : (2:ℕ)^6-1 = 3*3*7 := by decide
theorem b4_r17 : ((17:ℕ)^2+1)/2=5*29 := by decide
theorem b4_r5_center : Nat.Prime (2*(5:ℕ)^4-1) := by norm_num

theorem two_cycle7 (v : ℕ) : (2:Fin 7)^v=1 ∨ (2:Fin 7)^v=2 ∨ (2:Fin 7)^v=4 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ]
    rcases ih with h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide

theorem r97_right_impossible (v : ℕ) : (2:Fin 7)^v*97≠1 := by
  rcases two_cycle7 v with h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide

-- The only possible residue of r modulo 5 contradicts one of the conditions.
theorem b2_mod5_square : ∀ w : Fin 5, (2:Fin 5)*3*3≠w*w+1 := by decide
theorem b2_mod5_zero : ∀ C : Fin 5, C≠0 → (4:Fin 5)+1≠2*C := by decide

theorem b2_mod5 : ∀ r C w : Fin 5,
    r≠0 → C≠0 → r+1=2*C → 2*r+1≠0 →
    2*r*r=w*w+1 → r*r≠1 → False := by
  intro r C w hr hC hRC hX hY hdiff
  fin_cases r
  · exact hr (by decide)
  · exact hdiff (by decide)
  · exact hX (by decide)
  · exact (b2_mod5_square w) hY
  · exact (b2_mod5_zero C hC) hRC

theorem b3_resultant_two (r C : ℤ)
    (h : r∣3*C-1) (h' : r∣C+1) : r∣4 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨3*l-k, ?_⟩
  calc
    (4:ℤ) = 3*(C+1)-(3*C-1) := by ring
    _ = r*(3*l-k) := by rw [hk,hl]; ring

theorem b3_resultant_three (r C : ℤ)
    (h : r∣3*C-1) (h' : r∣C*C+1) : r∣10 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨9*l-k*(3*C+1), ?_⟩
  calc
    (10:ℤ) = 9*(C*C+1)-(3*C-1)*(3*C+1) := by ring
    _ = r*(9*l-k*(3*C+1)) := by rw [hk,hl]; ring

-- Small resultant in the V>R fourth-power orientation.
theorem fourth_power_resultant (r R C W : ℤ)
    (hC : C=3*W+2*R^2)
    (h1 : W∣2*(r-1)*C+1)
    (h2 : W∣2*r*R^4-1) :
    W ∣ 8*(r-1)^2-r := by
  obtain ⟨k,hk⟩ := h1
  obtain ⟨l,hl⟩ := h2
  have ha : 4*(r-1)*R^2+1=W*(k-6*(r-1)) := by
    calc
      4*(r-1)*R^2+1 = (2*(r-1)*C+1)-6*(r-1)*W := by rw [hC]; ring
      _ = W*(k-6*(r-1)) := by rw [hk]; ring
  refine ⟨r*(k-6*(r-1))*(4*(r-1)*R^2-1)-8*(r-1)^2*l, ?_⟩
  calc
    8*(r-1)^2-r =
        r*(4*(r-1)*R^2+1)*(4*(r-1)*R^2-1)-8*(r-1)^2*(2*r*R^4-1) := by ring
    _ = W*(r*(k-6*(r-1))*(4*(r-1)*R^2-1)-8*(r-1)^2*l) := by
      rw [ha,hl]
      ring

theorem fourth_resultant_height (r R W : ℤ)
    (hr : 13≤r) (hR : r≤R) (hW : R^4-2*R^2<3*W) :
    8*(r-1)^2-r < W := by
  have hr0 : 0≤r := by omega
  have hR0 : 0≤R := by omega
  have h2 : r^2≤R^2 := by
    have := mul_nonneg (show 0≤R-r by omega) (show 0≤R+r by omega)
    nlinarith
  have hsmall : 26≤R^2 := by
    have := mul_nonneg (show 0≤R-13 by omega) (show 0≤R+13 by omega)
    nlinarith
  have h4 := mul_nonneg (show 0≤R^2-26 by omega) (sq_nonneg R)
  nlinarith

theorem j2_last_chart (r R V s t : ℤ)
    (hr : 0<r) (hR : r≤R) (hV : 0<V) (hVR : V<R)
    (hs : 3*s=R+V) (ht : t=R^2+V^2)
    (heq : s*t^2=2*r*V^4-1) : False := by
  have hs0 : 0≤s := by omega
  have hv4 : 0≤V^4 := pow_nonneg (le_of_lt hV) 4
  by_cases h : R≤2*V
  · have hs2 : r≤2*s := by omega
    have ht2 : 2*V^2≤t := by
      have hp := mul_nonneg (show 0≤R-V by omega) (show 0≤R+V by omega)
      nlinarith
    have hts : 4*V^4≤t^2 := by
      have hp := mul_nonneg (show 0≤t-2*V^2 by linarith) (show 0≤t+2*V^2 by nlinarith)
      nlinarith
    have ha := mul_nonneg (show 0≤2*s-r by omega) hv4
    have hb := mul_nonneg hs0 (show 0≤t^2-4*V^4 by linarith)
    nlinarith
  · have ht4 : 4*V^2≤t := by
      have hp := mul_nonneg (show 0≤R-2*V by omega) (show 0≤R+2*V by omega)
      nlinarith
    have hts : 16*V^4≤t^2 := by
      have hp := mul_nonneg (show 0≤t-4*V^2 by linarith) (show 0≤t+4*V^2 by nlinarith)
      nlinarith
    have ha := mul_nonneg (show 0≤3*s-r by omega) hv4
    have hb := mul_nonneg hs0 (show 0≤t^2-16*V^4 by linarith)
    have hc := mul_nonneg (le_of_lt hr) hv4
    nlinarith

theorem final_r13 (r : ℕ) (hlo : 13≤r) (hhi : r≤34)
    (hmod : r%12=1) (hp : r.Prime) : r=13 := by
  interval_cases r <;> norm_num at *

theorem final_V4 (V : ℕ) (hlo : 4≤V) (hhi : 2*V<13)
    (hmod : V%4=0) : V=4 := by omega

theorem final_C9 : ¬ Nat.Prime 9 := by norm_num

#print axioms b1_large_a
#print axioms b1_a2
#print axioms mersenne16
#print axioms mersenne6
#print axioms b4_r17
#print axioms b4_r5_center
#print axioms two_cycle7
#print axioms r97_right_impossible
#print axioms b2_mod5_square
#print axioms b2_mod5_zero
#print axioms b2_mod5
#print axioms b3_resultant_two
#print axioms b3_resultant_three
#print axioms fourth_power_resultant
#print axioms fourth_resultant_height
#print axioms j2_last_chart
#print axioms final_r13
#print axioms final_V4
#print axioms final_C9

end RightSingleRadicalGap
