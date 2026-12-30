import CotaVentana30
import Malla28
namespace Cubic850.N30
open Finset Set Real MeasureTheory intervalIntegral Momentos26

/-- The nonnegative envelope of a shifted, variable-height grid is
controlled by a separate quadrature for each column. The chosen minor
need not contain all grid points. -/
theorem variableQuadrature {N H : ℕ} (J : Fin H → ℕ) (l : Fin N → Fin H) (m : Fin N → ℕ)
    (hm : ∀ j,m j < J (l j)) (hi : Function.Injective (fun j => ((l j).val,m j)))
    (f : Fin H → ℝ → ℝ) (hf : ∀ i,Continuous (f i)) (hf0 : ∀ i x,0 ≤ f i x)
    (K : ℝ) (hK : 0 < K) (D C : Fin H → ℝ) (hJ : ∀ i,(J i:ℝ)/K ≤ D i)
    (hC : ∀ i,0 ≤ C i)
    (hc : ∀ i,ConvexOn ℝ (Icc (-D i/2) (D i/2)) (fun z => f i z+C i*z^2/2)) :
    (∑ j,f (l j) (((m j:ℝ)-(J (l j)-1)/2)/K))/K ≤
      ∑ i : Fin H,((∫ x in (-D i/2)..(D i/2), f i x)+D i*C i/(8*K^2)) := by
  classical
  let g : Fin N → (i : Fin H) × Fin (J i) := fun j => ⟨l j,⟨m j,hm j⟩⟩
  have hg : Function.Injective g := by
    intro i j h
    apply hi
    have hh := congrArg (fun z : (i : Fin H) × Fin (J i) => (z.1.val,z.2.val)) h
    exact hh
  let w (a : (i : Fin H) × Fin (J i)) : ℝ := f a.1 (((a.2.val:ℝ)-(J a.1-1)/2)/K)
  have he : (∑ j,w (g j)) ≤ ∑ j,w j := by
    rw [←sum_image (f:=w) (s:=univ) (g:=g) hg.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hf0 _ _)
  have he' := div_le_div_of_nonneg_right he hK.le
  rw [Fintype.sum_sigma] at he'
  change (∑ j,w (g j))/K ≤ _
  apply le_trans he'
  rw [sum_div]
  apply sum_le_sum
  intro i _
  change (∑ j : Fin (J i),f i (((j.val:ℝ)-(J i-1)/2)/K))/K ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j => f i (((j:ℝ)-(J i-1)/2)/K))]
  exact latticeIntegral (hf i) (hf0 i) hK (hJ i) (hC i) (hc i)

theorem variableTrap {N H : ℕ} (J : Fin H → ℕ) (l : Fin N → Fin H) (m : Fin N → ℕ)
    (hm : ∀ j,m j < J (l j)) (hi : Function.Injective (fun j => ((l j).val,m j)))
    (f : Fin H → ℝ → ℝ) (hf : ∀ i,Continuous (f i)) (hf0 : ∀ i x,0 ≤ f i x)
    (K : ℝ) (hK : 0 < K) (D C : Fin H → ℝ) (hJ : ∀ i,(J i:ℝ)/K ≤ D i)
    (hC : ∀ i,0 ≤ C i)
    (hc : ∀ i,ConvexOn ℝ (Icc (-D i/2) (D i/2)) (fun z => f i z+C i*z^2/2))
    (M : ℕ) (hM : 0 < M) :
    (∑ j,f (l j) (((m j:ℝ)-(J (l j)-1)/2)/K))/K ≤
      ∑ i : Fin H,((D i/(M:ℝ) * (∑ j ∈ range M,
        (f i (-D i/2+j*(D i/M))+f i (-D i/2+(j+1)*(D i/M)))/2))+
        D i*C i*(D i/M)^2/8+D i*C i/(8*K^2)) := by
  apply (variableQuadrature J l m hm hi f hf hf0 K hK D C hJ hC hc).trans
  apply sum_le_sum
  intro i _
  have hD : 0 ≤ D i := (by positivity : 0 ≤ (J i:ℝ)/K).trans (hJ i)
  have hM' : (M:ℝ) ≠ 0 := by positivity
  have E : -D i/2+(M:ℝ)*(D i/M) = D i/2 := by field_simp <;> ring
  have hc' : ConvexOn ℝ (Icc (-D i/2) (-D i/2+M*(D i/M)))
      (fun z => f i z+C i*z^2/2) := by rw [E];exact hc i
  have H := compositeTrap (hf i) M (show 0≤D i/(M:ℝ) by positivity) (hC i) hc'
  rw [E] at H
  have he : (M:ℝ)*C i*(D i/M)^3/8 = D i*C i*(D i/M)^2/8 := by field_simp <;> ring
  rw [he] at H
  linarith only [H]

end Cubic850.N30
#print axioms Cubic850.N30.variableTrap
