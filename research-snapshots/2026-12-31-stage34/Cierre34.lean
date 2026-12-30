import Techo34
import TMin34
import Cierre33
namespace Cubic850.N32.Corners34
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
theorem exclusionSmall15_from_checks
    (HP : ∀ i : Fin 16,Params i)
    (H : ∀ i : Fin 16, ∀ r v : Fin 2, total i (rval i r) (tval i v) ≤ 71.10405+1.209*(rval i r-11.69))
    {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) (ht : t ≤ 3*(c/1169)) :
    False := by
  let n := c/1169
  obtain ⟨β,e,l,m,τ,hn,hc,hβ,hm,hi,hd,hmax,hlo⟩ := Revision33.preparedShift15 sol
  have hcU : c < 1169*(n+1) := by dsimp [n];omega
  have hK0 : 0 < (100*n:ℝ) := by
    have hh : 334 ≤ n := hn
    positivity
  have hT1 : (t:ℝ)/(100*n:ℝ) ≤ 0.03 := by
    apply (div_le_iff₀ hK0).mpr
    have hh' : (t:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast ht
    linarith
  have hcp := sol.copla27
  norm_num only [Nat.cast_ofNat] at hcp
  obtain ⟨i,pv,v,hp,hv,hR,hT,hA,hq,hcap⟩ := parameterMain hn hc hcU (N34.t_min263 sol) hcp hT1
  have hup := techoSlab hn sol.hq.one_lt hβ i (HP i) hcap (H i) hp hv hT hA hq e l m hm hi hd τ hmax
  have hcomb := mul_le_mul_of_nonneg_left N32.sharpCombined (sq_nonneg (100*n:ℝ))
  have hE : (71.10405+1.209*(Rmix i pv-11.69))*(100*n:ℝ)^2*log 2 =
      (71.10405*(100*n:ℝ)^2+1.209*(100*n:ℝ)*((c:ℝ)-1169*n))*log 2 := by
    rw [hR]
    field_simp <;> ring
  rw [hE] at hup
  have hG : 0 < 0.00005*(100*n:ℝ)^2*log 2 := by positivity
  dsimp [n] at hlo hup hcomb hG
  linarith only [hlo,hup,hcomb,hG]

/-- At this point the descending u=15 case is reduced to the explicit
finite rational certificate families of stages 33 and 34. -/
theorem exclusion15_from_checks
    (H33 : ∀ i : Fin 10, ∀ r v : Fin 2,
      Corners33.total i (Corners33.rval r) (Corners33.tval i v) ≤ 71.1039+1.209*(Corners33.rval r-11.69))
    (HP : ∀ i : Fin 16,Params i)
    (H : ∀ i : Fin 16, ∀ r v : Fin 2, total i (rval i r) (tval i v) ≤ 71.10405+1.209*(rval i r-11.69))
    {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) : False := by
  have ht := Corners33.exclusionLow15_from_checks H33 sol
  exact exclusionSmall15_from_checks HP H sol ht.le
end Cubic850.N32.Corners34
#print axioms Cubic850.N32.Corners34.exclusionSmall15_from_checks
#print axioms Cubic850.N32.Corners34.exclusion15_from_checks
