import General38
namespace Cubic850.N38
open Finset Polynomial
noncomputable section

def padeF (m n : ℕ) : ℚ[X] :=
  (padeA m n).comp (X^m)-X*(padeB m n).comp (X^m)

def determinant (m n : ℕ) : ℚ[X] :=
  padeA m n*padeB m (n+1)-padeA m (n+1)*padeB m n

theorem tailPos {m n j : ℕ} (hm : 2≤m) (hj : j≤n) {e : ℚ} (he : -1≤e) :
    0 < tailBlock m e n j := by
  apply prod_pos
  intro i hi
  have H : (2:ℚ)≤(m:ℚ) := by exact_mod_cast hm
  have I : (i:ℚ)+1≤(n:ℚ) := by exact_mod_cast (show i+1≤n by have := mem_range.mp hi;omega)
  nlinarith
theorem bPos {m n j : ℕ} (hm : 2≤m) (hj : j≤n) : 0 < bCoeff m n j := by
  unfold bCoeff scale
  have H : 0<(m:ℚ) := by exact_mod_cast (show 0<m by omega)
  exact div_pos (mul_pos (tailPos hm hj (by norm_num)) (tailPos hm (by omega) (by norm_num))) (by positivity)
theorem evalBPos {m n : ℕ} (hm : 2≤m) : 0 < (padeB m n).eval 1 := by
  unfold padeB
  simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
  apply sum_pos (fun j hj => bPos hm (by have := mem_range.mp hj;omega))
  exact ⟨0,mem_range.mpr (by omega)⟩

theorem detSplit (m n : ℕ) : (determinant m n).comp (X^m) =
    padeF m n*(padeB m (n+1)).comp (X^m) -
    padeF m (n+1)*(padeB m n).comp (X^m) := by
  unfold determinant padeF
  simp only [sub_comp,mul_comp]
  ring

theorem Fne {m n : ℕ} (hm : 2≤m) : padeF m n ≠ 0 := by
  intro h
  have H := padeExact (m:=m) (n:=n) hm
  change ¬ (X-1)^(2*n+2) ∣ padeF m n at H
  rw [h] at H
  exact H (dvd_zero _)

theorem detCompDvd {m n : ℕ} (hm : 2≤m) :
    (X-1)^(2*n+1) ∣ (determinant m n).comp (X^m) := by
  rw [detSplit]
  have H : (X-1)^(2*n+1) ∣ padeF m n := padeOrder hm
  have H' : (X-1)^(2*(n+1)+1) ∣ padeF m (n+1) := padeOrder hm
  exact dvd_sub (dvd_mul_of_dvd_left H _)
    (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (by omega)) H') _)

theorem detCompNe {m n : ℕ} (hm : 2≤m) :
    (determinant m n).comp (X^m) ≠ 0 := by
  intro h
  rw [detSplit,sub_eq_zero] at h
  have HB : 0 < ((padeB m (n+1)).comp (X^m)).eval 1 := by
    simpa only [eval_comp,eval_pow,eval_X,one_pow] using evalBPos (n:=n+1) hm
  have hB : (padeB m (n+1)).comp (X^m) ≠ 0 := by intro h; rw [h,eval_zero] at HB; linarith
  have hr : rootMultiplicity 1 ((padeB m (n+1)).comp (X^m))=0 :=
    rootMultiplicity_eq_zero (by intro h; change _ = 0 at h; linarith)
  have H' : (X-1)^(2*(n+1)+1) ∣ padeF m (n+1) := padeOrder hm
  have K : (X-1)^(2*n+2) ∣ padeF m n*(padeB m (n+1)).comp (X^m) := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (by omega)) H') _
  rw [← C_1,←le_rootMultiplicity_iff (mul_ne_zero (Fne hm) hB),rootMultiplicity_mul (mul_ne_zero (Fne hm) hB),hr,add_zero] at K
  have T := (le_rootMultiplicity_iff (Fne (n:=n) hm)).mp K
  rw [C_1] at T
  exact padeExact hm T

theorem compOrder {m : ℕ} (hm : 0<m) {F : ℚ[X]} (hF : F≠0) :
    rootMultiplicity 1 (F.comp (X^m)) = rootMultiplicity 1 F := by
  obtain ⟨q,hq,hnd⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hF 1
  let g : ℚ[X] := ∑ i ∈ range m, X^i
  have hg : g.eval 1 = (m:ℚ) := by simp [g]
  have hqv : q.eval 1 ≠ 0 := by
    intro H
    exact hnd (dvd_iff_isRoot.mpr H)
  have E : X^m-(1:ℚ[X])=(X-1)*g := by
    rw [mul_comm]; exact (geom_sum_mul (X:ℚ[X]) m).symm
  have H : F.comp (X^m) = (X-C (1:ℚ))^rootMultiplicity 1 F *
      (g^rootMultiplicity 1 F*q.comp (X^m)) := by
    conv_lhs => rw [hq]
    simp only [mul_comp,pow_comp,sub_comp,X_comp,C_comp,C_1,one_comp,E,mul_pow]
    ring
  have hp : (g^rootMultiplicity 1 F*q.comp (X^m)).eval 1 ≠ 0 := by
    simp only [eval_mul,eval_pow,hg,eval_comp,eval_X,one_pow]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hm.ne')) hqv
  have hp' : g^rootMultiplicity 1 F*q.comp (X^m) ≠ 0 := by intro h; rw [h,eval_zero] at hp; contradiction
  rw [H,mul_comm,rootMultiplicity_mul_X_sub_C_pow hp',rootMultiplicity_eq_zero hp,zero_add]

theorem degA (m n : ℕ) : (padeA m n).natDegree ≤ n := by
  unfold padeA
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj;omega)

theorem degB (m n : ℕ) : (padeB m n).natDegree ≤ n := by
  unfold padeB
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj;omega)

theorem detDegree (m n : ℕ) : (determinant m n).natDegree ≤ 2*n+1 := by
  unfold determinant
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · have H := natDegree_mul_le_of_le (degA m n) (degB m (n+1))
    exact H.trans (by omega)
  · have H := natDegree_mul_le_of_le (degA m (n+1)) (degB m n)
    exact H.trans (by omega)

/-- Consecutive determinant has no root other than 1. -/
theorem detFormula {m n : ℕ} (hm : 2≤m) :
    ∃ c : ℚ, c ≠ 0 ∧ determinant m n = C c*(X-1)^(2*n+1) := by
  have hD : determinant m n ≠ 0 := by
    intro h; exact detCompNe hm (by rw [h,zero_comp])
  have H := detCompDvd (m:=m) (n:=n) hm
  rw [← C_1,←le_rootMultiplicity_iff (detCompNe hm),compOrder (by omega) hD] at H
  have hd := (le_rootMultiplicity_iff hD).mp H
  obtain ⟨q,hq⟩ := hd
  have hq0 : q ≠ 0 := by intro h; rw [h,mul_zero] at hq; contradiction
  have hdq := detDegree m n
  rw [hq,((monic_X_sub_C (1:ℚ)).pow (2*n+1)).natDegree_mul' hq0,natDegree_pow,natDegree_X_sub_C,mul_one] at hdq
  have Hq : q.natDegree=0 := by omega
  have Eq := eq_C_of_natDegree_eq_zero Hq
  refine ⟨q.coeff 0,?_,?_⟩
  · intro h; apply hq0; rw [Eq,h,C_0]
  · rw [hq,Eq,C_1,mul_comm]; simp

theorem detEvalNe {m n : ℕ} (hm : 2≤m) {u : ℚ} (hu : u≠1) :
    (padeA m n).eval u*(padeB m (n+1)).eval u ≠
    (padeA m (n+1)).eval u*(padeB m n).eval u := by
  obtain ⟨c,hc,h⟩ := detFormula (n:=n) hm
  have E := congrArg (Polynomial.eval u) h
  simp only [determinant,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one] at E
  exact sub_ne_zero.mp (E.trans_ne (mul_ne_zero hc (pow_ne_zero _ (sub_ne_zero.mpr hu))))

end
end Cubic850.N38
#print axioms Cubic850.N38.detFormula
#print axioms Cubic850.N38.detEvalNe
