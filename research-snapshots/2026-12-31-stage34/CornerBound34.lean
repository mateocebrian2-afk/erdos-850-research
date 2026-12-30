import Grid34
namespace Cubic850.N32.Corners34
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
theorem total_cast (i : Fin 16) (R T : ℚ) :
    (total i R T:ℝ) = 10.0304*Ar R T+3*7.21075*(B:ℝ)+(fac i:ℝ)+(par:ℝ)+77*(cap i:ℝ)+
      0.000041+(tangent i:ℝ)-(offset i:ℝ)+
      (∑ j : Fin 4,((trap i j R T:ℝ)+(errY i j:ℝ)))+7*(errT i:ℝ) := by
  unfold total
  push_cast
  rw [A_cast]

theorem cornerBound (i : Fin 16) {p v : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (H : ∀ r t : Fin 2,total i (rval i r) (tval i t) ≤ 71.10405+1.209*(rval i r-11.69)) :
    10.0304*Ar (Rmix i p) (Tmix i v)+3*7.21075*(B:ℝ)+(fac i:ℝ)+(par:ℝ)+77*(cap i:ℝ)+
      0.000041+(tangent i:ℝ)-(offset i:ℝ)+
      corners p v (fun r t => ∑ j : Fin 4,((trap i j (rval i r) (tval i t):ℝ)+(errY i j:ℝ)))+
      7*(errT i:ℝ) ≤ 71.10405+1.209*(Rmix i p-11.69) := by
  have HC (r t : Fin 2) : (total i (rval i r) (tval i t):ℝ) ≤ 71.10405+1.209*((rval i r:ℝ)-11.69) := by
    have hh : (total i (rval i r) (tval i t):ℝ) ≤ ((71.10405+1.209*(rval i r-11.69):ℚ):ℝ) := by exact_mod_cast H r t
    push_cast at hh
    norm_num at hh ⊢
    exact hh
  have H' := corners_mono (p:=p) (v:=v) hp hv HC
  simp only [total_cast] at H'
  unfold corners mix at H' ⊢
  unfold Ar Rmix Tmix mix at *
  ring_nf at H' ⊢
  exact H'

end Cubic850.N32.Corners34
