import Close82
import Growth78
import Compare79
namespace Stage82
open Cubic850 Stage77 Stage78 Real
set_option maxHeartbeats 1500000

/-- At every feasible determinant plan, the right-hand logarithmic
    height must strictly exceed its proposed upper bound. -/
theorem noPlan82 {p q a b c d t u r : ℕ} {w L : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hw : 0<w)
    (he : w*log p=(t:ℝ)*log 3)
    (hl : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p) (hL : 1≤L)
    (hpL : 34.5 ≤ log p) (hP : feasible82 t w L) :
    L*(t:ℝ)*log 3 < (c:ℝ)*log 2+(d:ℝ)*log p := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,hcd,_,hd6,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  have hod : Odd d := Nat.odd_iff.mpr (by omega)
  have h3d : ¬3∣d := by omega
  obtain ⟨B,hB,hodd,hCong⟩ := signedLow67 hy hod hp h5
  by_contra! hupper
  exact close82 hB hodd h3d hod hcd hCong hw h5 (by omega) hL he hl hupper hpL hP

/-- Transfer a plan to d and to the actual q-height, retaining 49/50 of w. -/
theorem forced82 {p q a b c d t u r : ℕ} {w L : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hw : 0<w) (he : w*log p=(t:ℝ)*log 3) (hL : 1≤L)
    (P : feasible82 t w L) :
    (L-1)*w*log p < (u:ℝ)*log q ∧ (L-1)*w + 0.98*w < d := by
  obtain ⟨z,_,_,hz,hl,hy,_⟩ := window77 h hpmin hca
  have H := noPlan82 h hw he hl hL (Stage79.primeLog79 hpmin) P
  have hc := absorption78 h hpmin hca
  have hc' : ((t-u:ℕ):ℝ)*log 3 ≤ (t:ℝ)*log 3 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t u) (by positivity)
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  rw [mul_assoc, ←he] at H
  constructor
  · linarith only [H,hy,hz,he]
  · apply lt_of_mul_lt_mul_right _ hpl.le
    linarith only [H,hc,hc',he]

end Stage82

#print axioms Stage82.noPlan82
#print axioms Stage82.forced82
