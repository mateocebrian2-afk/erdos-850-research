import Log32
namespace Cubic850.N32
open Finset Matrix Real Set Momentos26 N30
set_option maxHeartbeats 1500000

noncomputable def hrow (k : Fin 7) : ℝ := (k.val:ℝ)-3
noncomputable def xcol (i : Fin 4) : ℝ := (i.val:ℝ)-3/2
noncomputable def ycol (i : Fin 4) : ℝ := (cq i:ℝ)-103/100
noncomputable def ordinate (n : ℕ) (i : Fin 4) (m : ℕ) : ℝ :=
  ycol i+((m:ℝ)-(heights n i-1)/2)/(100*n:ℝ)

theorem sizesAlpha (n : ℕ) (k : Fin 7) : (sizes n k:ℝ) = (aq k:ℝ)*(100*n:ℝ) := by
  fin_cases k <;> norm_num [sizes,aq] <;> ring

theorem rowSumZero {n : ℕ} (e : Index7 n) (σ : Equiv.Perm (Id7 n)) :
    ∑ j,hrow (e (σ j)).1 = 0 := by
  rw [offsetSum e σ]
  norm_num [Fin.sum_univ_succ,hrow,sizes]

theorem gridSumLe {n : ℕ} (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j)))
    (f : Fin 4 → ℕ → ℝ) (hf : ∀ i j,0 ≤ f i j) :
    (∑ j,f (l j) (m j)) ≤ ∑ i : Fin 4,∑ j : Fin (heights n i),f i j.val := by
  classical
  let g : Id7 n → (i : Fin 4) × Fin (heights n i) := fun j => ⟨l j,⟨m j,hm j⟩⟩
  have hg : Function.Injective g := fun i j h => hi (congrArg (fun z : (i : Fin 4) × Fin (heights n i) => (z.1.val,z.2.val)) h)
  let w (a : (i : Fin 4) × Fin (heights n i)) : ℝ := f a.1 a.2.val
  change (∑ j,w (g j)) ≤ _
  rw [←sum_image (f:=w) (s:=univ) (g:=g) hg.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hf _ _)).trans_eq (Fintype.sum_sigma _)

theorem verticalSum {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) :
    (∑ j : Id7 n,((shifts n (l j):ℝ)+(m j:ℝ))) ≤ 7.21127*(100*n:ℝ)^2 := by
  have H := gridSumLe l m hm hi (fun i j => (shifts n i:ℝ)+j) (by intro i j;positivity)
  have he (i : Fin 4) : (∑ j : Fin (heights n i),((shifts n i:ℝ)+(j.val:ℝ))) =
    (heights n i:ℝ)*(shifts n i:ℝ)+(heights n i:ℝ)*((heights n i:ℝ)-1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (shifts n i:ℝ)+(j:ℝ)),sum_add_distrib,
      sum_const,card_range,nsmul_eq_mul]
    have hh := sumSubNat (heights n i) 0
    simp only [Nat.sub_zero] at hh
    rw [hh]
  simp_rw [he] at H
  norm_num [Fin.sum_univ_succ,heights,shifts] at H ⊢
  have hn' : 334 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnn := mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n:ℝ) by positivity)
  have h := mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn')
  nlinarith only [H,hn',hnn,h]

noncomputable def hoff (k : Fin 7) : ℝ := (![-7/2,-2,-1/2,0,-1/2,-2,-7/2] : Fin 7 → ℝ) k
def henv (i : Fin 4) : ℝ := if i.val=0 ∨ i.val=3 then 1 else 0

theorem horizontalPoint (k : Fin 7) (i : Fin 4) : hrow k*xcol i+hoff k ≤ henv i := by
  fin_cases k <;> fin_cases i <;> norm_num [hrow,xcol,hoff,henv]

theorem horizontalSum {n : ℕ} (hn : 334 ≤ n) (e : Index7 n) (σ : Equiv.Perm (Id7 n))
    (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) :
    (∑ j,hrow (e (σ j)).1*xcol (l j)) ≤ 10.0304*(100*n:ℝ) := by
  have H := gridSumLe l m hm hi (fun i _ => henv i) (by intro i j;change 0 ≤ henv i;unfold henv;split_ifs <;> norm_num)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  have Hr : (∑ i : Fin 4,(heights n i:ℝ)*henv i) = 316*(n:ℝ)+12 := by norm_num [Fin.sum_univ_succ,heights,henv];ring
  rw [Hr] at H
  have hp := sum_le_sum (s:=(univ : Finset (Id7 n))) (fun j _ => horizontalPoint (e (σ j)).1 (l j))
  rw [sum_add_distrib,offsetSum e σ hoff] at hp
  have he : (∑ k,(sizes n k:ℝ)*hoff k) = -687*(n:ℝ) := by norm_num [Fin.sum_univ_succ,sizes,hoff];ring
  rw [he] at hp
  have hn' : 334 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [H,hp,hn']

theorem ordinateBound {n : ℕ} (hn : 334 ≤ n) (i : Fin 4) {m : ℕ} (hm : m < heights n i) :
    ((m:ℝ)-(heights n i-1)/2)/(100*n:ℝ) ∈ Icc (-(dq i:ℝ)/2) ((dq i:ℝ)/2) := by
  have hK : 0 < (100*n:ℝ) := by positivity
  have h := heightBound hn i
  have h' := (div_le_iff₀ hK).mp h
  have hm' : (m:ℝ)+1 ≤ heights n i := by exact_mod_cast hm
  constructor
  · apply (le_div_iff₀ hK).mpr
    linarith only [h',Nat.cast_nonneg (α:=ℝ) m]
  · apply (div_le_iff₀ hK).mpr
    linarith only [h',hm']

theorem yAbs {n : ℕ} (hn : 334 ≤ n) (i : Fin 4) {m : ℕ} (hm : m < heights n i) :
    |ordinate n i m| ≤ 1.031 := by
  have H := ordinateBound hn i hm
  have H₁ := H.1
  have H₂ := H.2
  rw [abs_le]
  unfold ordinate
  fin_cases i <;> norm_num [ycol,cq,dq] at H₁ H₂ ⊢ <;> constructor <;> linarith

theorem dotHorizontal {n : ℕ} (e : Index7 n) (σ : Equiv.Perm (Id7 n)) (l : Id7 n → Fin 4) :
    (∑ j,hrow (e (σ j)).1*xcol (l j)) =
    (dotAny e (fun j => (l j).val) σ:ℝ)-3*(∑ j,((l j).val:ℝ)) := by
  have H := rowSumZero e σ
  have he (j : Id7 n) : hrow (e (σ j)).1*xcol (l j) =
    ((e (σ j)).1.val:ℝ)*((l j).val:ℝ)-3*((l j).val:ℝ)-3/2*hrow (e (σ j)).1 := by
    unfold hrow xcol;ring
  simp_rw [he,sum_sub_distrib,←mul_sum,H,mul_zero,sub_zero]
  unfold dotAny
  push_cast
  simp_rw [mul_comm]

theorem dotVertical {n : ℕ} (hn : 334 ≤ n) (e : Index7 n) (σ : Equiv.Perm (Id7 n))
    (l : Id7 n → Fin 4) (m : Id7 n → ℕ) :
    (100*n:ℝ)*(∑ j,hrow (e (σ j)).1*ordinate n (l j) (m j)) =
    (dotAny e (fun j => shifts n (l j)+m j) σ:ℝ)-3*(∑ j : Id7 n,((shifts n (l j):ℝ)+(m j:ℝ))) := by
  have H := rowSumZero e σ
  have he (j : Id7 n) : (100*n:ℝ)*(hrow (e (σ j)).1*ordinate n (l j) (m j)) =
    ((e (σ j)).1.val:ℝ)*((shifts n (l j):ℝ)+(m j:ℝ))-3*((shifts n (l j):ℝ)+(m j:ℝ))-
    hrow (e (σ j)).1*((103/100:ℝ)*(100*n:ℝ)+5/2) := by
    have hh := centerIdentity hn (l j) (m j)
    unfold hrow ordinate ycol
    nlinarith only [congrArg (fun x : ℝ => (((e (σ j)).1.val:ℝ)-3)*x) hh]
  rw [mul_sum]
  simp_rw [he,sum_sub_distrib,←mul_sum,←sum_mul,H,zero_mul,sub_zero]
  unfold dotAny
  push_cast
  simp_rw [mul_comm]

theorem log3Upper : log 3 ≤ 1.584964*log 2 := by
  have H : (3:ℕ)^971 ≤ 2^1539 := by native_decide
  have H' : (3:ℝ)^971 ≤ 2^1539 := by exact_mod_cast H
  have hh := log_le_log (by positivity : 0 < (3:ℝ)^971) H'
  rw [log_pow,log_pow] at hh
  norm_num at hh
  linarith only [hh,log_nonneg (by norm_num : (1:ℝ)≤2)]

theorem signedYBound {n : ℕ} (hn : 334 ≤ n) (e : Index7 n) (σ : Equiv.Perm (Id7 n))
    (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j)) :
    -21.651*(100*n:ℝ) ≤ ∑ j,hrow (e (σ j)).1*ordinate n (l j) (m j) := by
  have H (j : Id7 n) : -(3*1.031:ℝ) ≤ hrow (e (σ j)).1*ordinate n (l j) (m j) := by
    have hk : |hrow (e (σ j)).1| ≤ 3 := by
      unfold hrow
      have hh : ((e (σ j)).1.val:ℝ) ≤ 6 := by exact_mod_cast (show (e (σ j)).1.val≤6 by have := (e (σ j)).1.isLt;omega)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (e (σ j)).1.val]
    have hy := yAbs hn (l j) (hm j)
    have h := mul_le_mul hk hy (abs_nonneg _) (by norm_num : (0:ℝ)≤3)
    rw [←abs_mul] at h
    linarith only [(abs_le.mp h).1]
  have h := sum_le_sum (s:=(univ : Finset (Id7 n))) (fun j _ => H j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  linarith only [h]

end Cubic850.N32
#print axioms Cubic850.N32.verticalSum
#print axioms Cubic850.N32.horizontalSum
