import Cierre32
import LastSlab32
namespace Cubic850.N32.Slabs
open Finset Set Real Momentos26

/-- An unconditional Lean-certified exclusion even before all slabs are checked. -/
theorem exclusionLast15 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) :
    t ≤ 47*(c/1169) := by
  by_contra! h
  let n := c/1169
  obtain ⟨β,e,l,m,τ,hn,hc,hβ,hm,hi,hd,hmax,hlo⟩ := preparedSharp15 sol
  have hcU : c < 1169*(n+1) := by dsimp [n];omega
  obtain ⟨_,_,hz,_,_,_,_,_,_,_⟩ := sol.altos26 (by decide)
  have hcP := sol.copla27
  norm_num only [Nat.cast_ofNat] at hcP
  have hK0 : 0 < (100*n:ℝ) := by positivity
  have hT : 0.47 < (t:ℝ)/(100*n:ℝ) := by
    apply (lt_div_iff₀ hK0).mpr
    have hh : (47:ℝ)*n < (t:ℝ) := by exact_mod_cast h
    linarith
  obtain ⟨i,hiT,hiA⟩ := parameterHigh hn hcU hz hcP (by linarith : 0.22 ≤ (t:ℝ)/(100*n:ℝ))
  have hi25 : i = (25:Fin 26) := by
    apply Fin.ext
    have hh := hiT.2
    have hh' : 0.47 < (high i:ℝ) := hT.trans_le hh
    norm_num [high] at hh'
    have h24 : (24:ℝ) < (i.val:ℝ) := by linarith only [hh']
    have h24' : 24 < i.val := by exact_mod_cast h24
    have hlt := i.isLt
    omega
  subst i
  have hup := techoSlab hn sol.hq.one_lt hβ (25:Fin 26) (valid_params 25) last_total hiT hiA e l m hm hi hd τ hmax
  have hcR : 0 ≤ (c:ℝ)-1169*n := sub_nonneg.mpr (by exact_mod_cast hc)
  have hR : 0 ≤ 1.209*(100*n:ℝ)*((c:ℝ)-1169*n)*log 2 := by positivity
  have hG : 0 < 0.0041*(100*n:ℝ)^2*log 2 := by positivity
  dsimp [n] at hlo hup hR hG
  linarith only [hlo,hup,hR,hG]

end Cubic850.N32.Slabs
#print axioms Cubic850.N32.Slabs.exclusionLast15
