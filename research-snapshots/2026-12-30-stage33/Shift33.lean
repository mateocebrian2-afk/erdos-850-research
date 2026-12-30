import Log32
namespace Cubic850.N32.Revision33
open Finset Matrix Real N30 Momentos26
set_option maxHeartbeats 1500000
noncomputable def sShift (n : ℕ) (k : Fin 7) : ℝ := sraw n k-5/2*(k.val:ℝ)

/-- The vertical lattice center has an exact +5/2 offset. Charge it
in the arithmetic dual offsets, rather than discarding it. -/
theorem Ushift_le {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (k : Fin 7) (j : Id7 n) :
    Uraw n l m j ≤ (k.val:ℝ)*(shifts n (l j)+m j)+sShift n k+
       lraw n k (N29.residue3 (fun j => (l j).val) j) := by
  let z := ((m j:ℝ)-(heights n (l j)-1)/2)/(100*n:ℝ)
  have he := envr_ge (l j) k z
  have H := mul_le_mul_of_nonneg_left he (show 0 ≤ (100*n:ℝ) by positivity)
  have Hc := centerIdentity hn (l j) (m j)
  change _ = (100*n:ℝ)*((cq (l j):ℝ)+z)+5/2 at Hc
  have hr : r3 (l j) = N29.residue3 (fun j => (l j).val) j := rfl
  rw [←hr]
  unfold Uraw sShift sraw lraw fr at *
  change (100*n:ℝ)*(21636/100000-envr (l j) z) ≤ _
  nlinarith only [H, congrArg (fun x : ℝ => (k.val:ℝ)*x) Hc]

theorem offsetShift (n : ℕ) :
    ∑ k,(sizes n k:ℝ)*sShift n k =
      (∑ k,(sizes n k:ℝ)*sraw n k)-52.5*(100*n:ℝ) := by
  unfold sShift
  simp_rw [mul_sub,sum_sub_distrib]
  congr 1
  norm_num [Fin.sum_univ_succ,sizes]
  ring

theorem coupledShiftCoefficient {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) :
    16.5257*(100*n:ℝ)^2+52.5*(100*n:ℝ) ≤
      (∑ j,Uraw n l m j)-(∑ k,(sizes n k:ℝ)*sShift n k)-
      (∑ k,∑ v,(lraw n k v)^2/(2*(1+N29.geom 3 8)))-
      (1+N29.geom 3 8+2*(8:ℕ))*(700*n:ℝ)/2-
      ((∑ k,(sizes n k:ℝ)^2)-(700*n:ℝ))/4-1 := by
  rw [offsetShift]
  linarith only [coupledCoefficient hn l m hm hi]

/-- Fully numerical lower bound for the real determinant with the
maximum horizontal exponent retained, but no minimum vertical exponent. -/
theorem quantitativeShift15 {n t c : ℕ} (e : Index7 n) (l : Id7 n → Fin 4)
    (m : Id7 n → ℕ) (B : ℤ)
    (hn : 334 ≤ n) (hc : 1169*n ≤ c) (hcU : c < 1169*(n+1)) (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) (hB : B ≠ 0) (ho : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (hd : (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0) :
    let L : Id7 n → ℕ := fun j => (l j).val
    let M : Id7 n → ℕ := fun j => shifts n (l j)+m j
    ∃ (τ : Equiv.Perm (Id7 n)),
      (∀ σ,dotAny e L σ ≤ dotAny e L τ) ∧
      (100*n:ℝ)^2*(44.2284*log 2 + 16.5257*log 3 + 0.2942*log 5)+52.5*(100*n:ℝ)*log 3+1.209*(100*n:ℝ)*((c:ℝ)-1169*n)*log 2 <
      log |(inter e (fun j => t*L j+15*M j)
        (fun j => (B:ℝ)⁻¹^(L j)*(-3:ℝ)^(M j))).det| +
        (dotAny e L τ:ℝ)*log |(B:ℝ)| := by
  intro L M
  obtain ⟨τ,hmax,H⟩ := coupledWindowVariable15 e l m B hn hc hcU hm hi hB ho hcon hd
    8 (sShift n) (lraw n) (Uraw n l m) (Ushift_le hn l m)
  have Hp := mul_le_mul_of_nonneg_right (coupledShiftCoefficient hn l m hm hi)
    (log_nonneg (by norm_num : (1:ℝ)≤3))
  refine ⟨τ,hmax,?_⟩
  norm_num at H Hp ⊢
  linarith only [H,Hp]

theorem preparedShift15 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 15) :
    let n := c/1169
    ∃ (B : ℤ) (e : Index7 n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
      (τ : Equiv.Perm (Id7 n)),
      334 ≤ n ∧ 1169*n ≤ c ∧
      (B=(q:ℤ) ∨ B=-(q:ℤ)) ∧ (∀ j,m j < heights n (l j)) ∧
      Function.Injective (fun j => ((l j).val,m j)) ∧
      (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0 ∧
      (∀ σ,dotAny e (fun j => (l j).val) σ ≤ dotAny e (fun j => (l j).val) τ) ∧
      (100*n:ℝ)^2*(44.2284*log 2+16.5257*log 3+0.2942*log 5)+52.5*(100*n:ℝ)*log 3+1.209*(100*n:ℝ)*((c:ℝ)-1169*n)*log 2 <
        log |(inter e (fun j => t*(l j).val+15*(shifts n (l j)+m j))
          (fun j => (B:ℝ)⁻¹^((l j).val)*(-3:ℝ)^(shifts n (l j)+m j))).det| +
          (dotAny e (fun j => (l j).val) τ:ℝ)*log q := by
  intro n
  obtain ⟨hc,htu,hz,B,w,hB,ho,hcon,hw,he⟩ := s.altos26 (by decide)
  have hc' : 390780 < c := by have := s.grande.2;have := s.mil.2.1;omega
  have hn : 334 ≤ n := by dsimp [n];omega
  have hc'' : 1169*n ≤ c := by dsimp [n];omega
  have hcU : c < 1169*(n+1) := by dsimp [n];omega
  have hB0 : B ≠ 0 := by rcases hB with rfl|rfl <;> simp [s.hq.ne_zero]
  have hBabs : |(B:ℝ)| = (q:ℝ) := by rcases hB with rfl|rfl <;> simp
  obtain ⟨e⟩ := index7 n
  have hn0 : 0 < n := by omega
  obtain ⟨hj,hca⟩ := heightsCard hn0
  obtain ⟨l,m,hm,hi,hd⟩ := variableMinor hB0 htu (by decide : 4≤15) (sizesPos hn0)
    (heights n) (shifts n) hj hca e
  obtain ⟨τ,hmax,H⟩ := quantitativeShift15 e l m B hn hc'' hcU hm hi hB0 ho hcon hd
  rw [hBabs] at H
  exact ⟨B,e,l,m,τ,hn,hc'',hB,hm,hi,hd,hmax,H⟩

end Cubic850.N32.Revision33
#print axioms Cubic850.N32.Revision33.preparedShift15
