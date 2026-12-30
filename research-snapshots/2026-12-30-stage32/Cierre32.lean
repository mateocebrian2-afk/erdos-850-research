import Techo32
namespace Cubic850.N32.Slabs
open Finset Set Real Momentos26

/-- All analytic and arithmetic steps are formalized. The only input here
is the finite rational certificate, checked separately. -/
theorem exclusionHigh15_from_checks (H : ∀ i : Fin 26,total i ≤ 71.100)
    {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) :
    t < 22*(c/1169) := by
  by_contra! h
  let n := c/1169
  obtain ⟨β,e,l,m,τ,hn,hc,hβ,hm,hi,hd,hmax,hlo⟩ := preparedSharp15 sol
  have hcU : c < 1169*(n+1) := by dsimp [n];omega
  obtain ⟨_,_,hz,_,_,_,_,_,_,_⟩ := sol.altos26 (by decide)
  have hcP := sol.copla27
  norm_num only [Nat.cast_ofNat] at hcP
  have hK0 : 0 < (100*n:ℝ) := by positivity
  have hT : 0.22 ≤ (t:ℝ)/(100*n:ℝ) := by
    apply (le_div_iff₀ hK0).mpr
    have hh : (22:ℝ)*n ≤ (t:ℝ) := by exact_mod_cast h
    linarith
  obtain ⟨i,hiT,hiA⟩ := parameterHigh hn hcU hz hcP hT
  have hup := techoSlab hn sol.hq.one_lt hβ i (valid_params i) (H i) hiT hiA e l m hm hi hd τ hmax
  have hcR : 0 ≤ (c:ℝ)-1169*n := sub_nonneg.mpr (by exact_mod_cast hc)
  have hR : 0 ≤ 1.209*(100*n:ℝ)*((c:ℝ)-1169*n)*log 2 := by positivity
  have hG : 0 < 0.0041*(100*n:ℝ)^2*log 2 := by positivity
  dsimp [n] at hlo hup hR hG
  linarith only [hlo,hup,hR,hG]

end Cubic850.N32.Slabs
#print axioms Cubic850.N32.Slabs.exclusionHigh15_from_checks
