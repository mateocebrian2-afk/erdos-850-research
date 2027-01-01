import Growth78
import GlobalPlans78

namespace Stage78
open Real Cubic850 Stage77
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2000

/-- This transfer assumes the coarse degree bound explicitly.
    See BIVARIATE.md for the separate mathematical derivation. -/
theorem globalShift78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hd : d < 147000000000000) :
    (t:ℝ)*log 3 < 1502*log p := by
  obtain ⟨w,_,htw,he,_⟩ := window77 h hpmin hca
  have H : (d:ℝ) < 147000000000000 := by exact_mod_cast hd
  rw [←he]
  apply mul_lt_mul_of_pos_right _ (log_pos (by exact_mod_cast (show 1<p by omega)))
  by_contra! hcut
  rcases le_total w 1860 with h'|h'
  · have P : ∃ L : ℝ, 1 ≤ L ∧ 147000000000000 ≤ (L-1)*w ∧ Stage76.feasible76 t w L := by
      rcases le_total w 1520 with h''|h''
      · exact global1502 t w hcut h'' htw
      · exact global1520 t w h'' h' htw
    obtain ⟨L,hL,hcost,hP⟩ := P
    have hforce := (forced78 h hpmin hca (by positivity) he hL hP).2
    linarith only [H,hforce,hcost,hcut]
  · have hforce := (growth78 h hpmin hca he (by linarith only [h'])).2
    have hs : 43.1 ≤ √w := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have he' : (2:ℝ)^47*(17/16) ≤ target78 (√w) := by
      apply (log_le_iff_le_exp (by positivity)).mp
      rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow]
      push_cast
      linarith only [hs,log_two_lt_d9,log_le_sub_one_of_pos (show (0:ℝ)<17/16 by norm_num)]
    linarith only [H,hforce,he',hcut]

/-- Candidate pairs under the separate, unformalized bound b*u ≤ 1674. -/
def candidates78 : List (ℕ × ℕ) :=
  (List.range 139).flatMap fun i =>
    let u := 2*i+3
    (List.range (279/u)).map fun j => (6*(j+1),u)

theorem count78 : candidates78.length=628 := by decide +kernel

theorem mem78 {b u : ℕ} (h6 : 6 ∣ b) (hb : 0<b) (hu : 3≤u)
    (ho : Odd u) (hbound : b*u ≤ 1674) :
    (b,u) ∈ candidates78 ∧ b≤558 ∧ u≤279 := by
  obtain ⟨j,hj⟩ := h6
  have hu' : u≤279 := by
    have H := Nat.mul_le_mul_right u (show 6≤b by omega)
    omega
  have hb' : b≤558 := by
    have H := Nat.mul_le_mul_left b hu
    omega
  refine ⟨?_,hb',hu'⟩
  have ho' := Nat.odd_iff.mp ho
  have hi : 2*((u-3)/2)+3=u := by omega
  unfold candidates78
  apply List.mem_flatMap.mpr
  refine ⟨(u-3)/2,List.mem_range.mpr (by omega),?_⟩
  simp only [hi]
  apply List.mem_map.mpr
  have hju : j*u≤279 := by rw [hj,Nat.mul_assoc] at hbound; omega
  have hj' := (Nat.le_div_iff_mul_le (by omega : 0<u)).mpr hju
  exact ⟨j-1,List.mem_range.mpr (by omega),Prod.ext (by dsimp; omega) rfl⟩

end Stage78
#print axioms Stage78.globalShift78
#print axioms Stage78.count78
#print axioms Stage78.mem78
