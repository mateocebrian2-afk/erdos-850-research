import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pair of weighted inequalities at the exceptional row and its complement. -/
namespace Stage105
set_option maxHeartbeats 2400000

private theorem combine105 {u l L T A B c : ℝ} (hl : 0≤l) (hu : l≤u) (hu1 : u≤1)
    (hc : 0<c) (hG : A+B≤T+c)
    (ha : (1-l)*T+l*(2+u)*L ≤ (3+u-l)*A)
    (hb : 2*((1-u)*T+u*(2+l)*L) ≤ (3+l-u)*B) :
    let d := u-l
    (d^2*l + 4*d^2 + d*l^2 + 11*d*l + 12*d + 9*l^2 + 18*l)*L
      - (d^2 + d*l + 5*d + 9*l)*T ≤ 9*c := by
  dsimp only
  have ha' := mul_le_mul_of_nonneg_right ha (show 0≤3+l-u by linarith)
  have hb' := mul_le_mul_of_nonneg_right hb (show 0≤3+u-l by linarith)
  have hG' := mul_le_mul_of_nonneg_right hG
    (mul_nonneg (show 0≤3+l-u by linarith) (show 0≤3+u-l by linarith))
  linarith only [ha',hb',hG', mul_nonneg (sq_nonneg (u-l)) hc.le]

theorem convex105 {u l L T A B c : ℝ} (hl : 0≤l) (hu : l≤u) (hu1 : u≤1)
    (hc : 0<c) (hL : 22*c≤L) (hT : T≤2*L+c) (hG : A+B≤T+c)
    (ha : (1-l)*T+l*(2+u)*L ≤ (3+u-l)*A)
    (hb : 2*((1-u)*T+u*(2+l)*L) ≤ (3+l-u)*B)
    (hs : 3*u ≤ 1 → 3*T≤5*L ∧ 18*c≤5*u*L) :
    False := by
  let d := u-l
  have hd : 0≤d := by unfold d; linarith
  have he : u=d+l := by unfold d; ring
  have h1 : 0<L := by linarith
  have H := combine105 hl hu hu1 hc hG ha hb
  let F := d^2 + d*l + 5*d + 9*l
  have hf : 0≤F := by unfold F; positivity
  change (d^2*l + 4*d^2 + d*l^2 + 11*d*l + 12*d + 9*l^2 + 18*l)*L - F*T ≤ 9*c at H
  rcases le_total (3*u) 1 with h|h
  · obtain ⟨ht,hc'⟩ := hs h
    have H' := mul_le_mul_of_nonneg_left ht hf
    have hh : 3*u*L≤9*c := by
      rw [he]
      unfold F at H H'
      linarith only [H,H',show 0≤(3*d^2*l + 7*d^2 + 3*d*l^2 + 28*d*l + 2*d + 27*l^2)*L by positivity]
    linarith
  have H' := mul_le_mul_of_nonneg_left hT hf
  have hfc : F*c≤9*u*c := by
    apply mul_le_mul_of_nonneg_right _ hc.le
    unfold F
    rw [he]
    nlinarith only [hd, mul_le_mul_of_nonneg_left (show d+l≤1 by linarith) hd]
  have h2 : 2*u*L≤9*c+9*u*c := by
    have hv : 0≤(d^2*l+2*d^2+d*l^2+l+3*l*(3*(d+l)-1))*L := by
      have hh : 0≤3*(d+l)-1 := by linarith
      positivity
    rw [he]
    unfold F at H H' hfc
    rw [he] at hfc
    linarith only [H,H',hfc,hv]
  linarith only [h2,hc,mul_le_mul_of_nonneg_left hL (hl.trans hu),mul_le_mul_of_nonneg_right h hc.le]
end Stage105
