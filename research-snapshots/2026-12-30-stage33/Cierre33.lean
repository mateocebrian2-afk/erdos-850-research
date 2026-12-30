import Techo33
import Shift33
import Final32
namespace Cubic850.N32.Corners33
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
theorem exclusionLow15_from_checks
    (H : ∀ i : Fin 10, ∀ r v : Fin 2, total i (rval r) (tval i v) ≤ 71.1039+1.209*(rval r-11.69))
    {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) : t < 3*(c/1169) := by
  by_contra! h
  let n := c/1169
  obtain ⟨β,e,l,m,τ,hn,hc,hβ,hm,hi,hd,hmax,hlo⟩ := Revision33.preparedShift15 sol
  have hcU : c < 1169*(n+1) := by dsimp [n];omega
  have hK0 : 0 < (100*n:ℝ) := by
    have hh : 334 ≤ n := hn
    positivity
  have hT0 : 0.03 ≤ (t:ℝ)/(100*n:ℝ) := by
    apply (le_div_iff₀ hK0).mpr
    have hh : (3:ℝ)*n ≤ (t:ℝ) := by exact_mod_cast h
    linarith
  have hT1 : (t:ℝ)/(100*n:ℝ) ≤ 0.22 := by
    apply (div_le_iff₀ hK0).mpr
    have hh := N32.Slabs.exclusionHigh15 sol
    have hh' : (t:ℝ) < 22*(n:ℝ) := by exact_mod_cast hh
    linarith
  have hcp := sol.copla27
  norm_num only [Nat.cast_ofNat] at hcp
  obtain ⟨i,pv,v,hp,hv,hR,hT,hA,hq⟩ := parameterMain hn hc hcU hcp hT0 hT1
  have hup := techoSlab hn sol.hq.one_lt hβ i (valid_params i) (H i) hp hv hT hA hq e l m hm hi hd τ hmax
  have hcomb := mul_le_mul_of_nonneg_left N32.sharpCombined (sq_nonneg (100*n:ℝ))
  have hE : (71.1039+1.209*(Rmix pv-11.69))*(100*n:ℝ)^2*log 2 =
      (71.1039*(100*n:ℝ)^2+1.209*(100*n:ℝ)*((c:ℝ)-1169*n))*log 2 := by
    rw [hR]
    field_simp <;> ring
  rw [hE] at hup
  have hG : 0 < 0.0002*(100*n:ℝ)^2*log 2 := by positivity
  dsimp [n] at hlo hup hcomb hG
  linarith only [hlo,hup,hcomb,hG]
end Cubic850.N32.Corners33
#print axioms Cubic850.N32.Corners33.exclusionLow15_from_checks
