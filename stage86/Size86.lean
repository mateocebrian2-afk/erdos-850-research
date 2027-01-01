import Params86
namespace Stage86
open Real
set_option maxHeartbeats 1300000

/-- A rank cost estimate useful when the matrix dimension is at most
    the cube of the truncation length. -/
theorem sizeCube86 {J N : ℕ} (hj : 5000≤J) (hn : 0<N) (hu : N≤J^3) :
    log N+1≤0.1*J := by
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have hj' : 5000≤(J:ℝ) := by exact_mod_cast hj
  have hj0 : 0<(J:ℝ) := by linarith
  have h1 := Real.log_le_log hn' (show (N:ℝ)≤(J:ℝ)^3 by exact_mod_cast hu)
  rw [Real.log_pow] at h1
  push_cast at h1
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<J/100 by positivity)
  rw [Real.log_div hj0.ne' (by norm_num)] at h2
  have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ)<100 by norm_num)
  linarith only [h1,h2,h3,hj']

/-- Dimension and truncation hypotheses for the two-variable matrix. -/
theorem size86 {p d M E T h K I V W J N : ℕ} (H : Params86 p d M E T h K I V W)
    (hw : W=4*h^2) (hj : J=h*K) (hn : 2*N=W*K*(K+1)) :
    0<N ∧ 100≤J ∧ log N+1≤0.1*J := by
  have hh := H.hmin
  have hk := H.kmin
  have hw0 : 0<W := by rw [hw]; positivity
  have hn0 : 0<N := by
    have hu : 0<W*K*(K+1) := by positivity
    omega
  have hki : I ≤ K := by
    have h1 := Nat.mul_le_mul_right I (show 300000≤300000*h by omega)
    have h2 := H.iupper
    omega
  have hj0 : 5000≤J := by
    have hi := H.imin
    exact (show 5000≤K by omega).trans
      (hj ▸ Nat.le_mul_of_pos_left K (by omega : 0<h))
  refine ⟨hn0,by omega,sizeCube86 hj0 hn0 ?_⟩
  have hu : 2*N ≤ 2*J^3 := by
    rw [hn,hw,hj]
    calc
      _ ≤ 4*h^2*K*(2*K) := by gcongr;omega
      _ = 2*(h*K)^2*4 := by ring
      _ ≤ 2*(h*K)^2*(h*K) := by gcongr;omega
      _ = 2*(h*K)^3 := by ring
  omega

end Stage86
#print axioms Stage86.sizeCube86
#print axioms Stage86.size86
