import Ratio80
import PairDef80
namespace Stage80
open Finset Stage79
set_option maxHeartbeats 1300000

/-- After adding row j the partial sum still has magnitude at least
    that of the last row, by the reverse triangle inequality. -/
private theorem dominantSum80 (m : ℕ) (f : ℕ → ℤ) (hf : 0 < |f m|)
    (hstep : ∀ j < m, 2*|f (j+1)| < |f j|) :
    ∑ j ∈ range (m+1), f j ≠ 0 := by
  have H (j : ℕ) (hj : j ≤ m) : |f j| ≤ |∑ i ∈ range (j+1), f i| := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hi := ih (by omega)
      have hs := hstep j hj
      let S := ∑ i ∈ range (j+1), f i
      have ht := abs_add_le (S+f (j+1)) (-f (j+1))
      rw [add_neg_cancel_right, abs_neg] at ht
      rw [sum_range_succ]
      change |f (j+1)| ≤ |S + f (j+1)|
      change |f j| ≤ |S| at hi
      linarith only [hi,hs,ht]
  exact abs_pos.mp (hf.trans_le (H m le_rfl))

private theorem pairedAbs80 {A B x T : ℤ} (hx : 4*T < x) (hT : 0 < T)
    (h : |A| ≤ T*|B|) :
    3*(|B| *x) ≤ 4*|A+B*x| ∧ 4*|A+B*x| ≤ 5*(|B| *x) := by
  have hx0 : 0 < x := by linarith
  have H := mul_le_mul_of_nonneg_right hx.le (abs_nonneg B)
  have hlo := abs_add_le (-A) (A+B*x)
  rw [neg_add_cancel_left,abs_neg,abs_mul,abs_of_pos hx0] at hlo
  have hhi := abs_add_le A (B*x)
  rw [abs_mul,abs_of_pos hx0] at hhi
  constructor <;> linarith only [h,H,hlo,hhi]

private theorem pairedStep80 {A B A' B' x z T N : ℤ}
    (hx : 4*T < x) (hT : 0 < T) (hz : 8*N < |z|) (hN : 0 < N)
    (h : |A| ≤ T*|B|) (h' : |A'| ≤ T*|B'|) (hb : B ≠ 0)
    (hr : |B'| ≤ N*|B|) :
    2*|A'+B'*x| < |A+B*x| *|z| := by
  have hx0 : 0 < x := by linarith
  have hbx : 0 < |B| *x := mul_pos (abs_pos.mpr hb) hx0
  linarith only [mul_le_mul_of_nonneg_right (pairedAbs80 hx hT h).1 (abs_nonneg z),
    (pairedAbs80 hx hT h').2, mul_le_mul_of_nonneg_right hr hx0.le,
    mul_lt_mul_of_pos_right hz hbx, mul_pos hN hbx]

private theorem pairedSeries80 (m : ℕ) (A B : ℕ → ℤ) {x z T N : ℤ}
    (hx : 4*T < x) (hT : 0 < T) (hz : 8*N < |z|) (hN : 0 < N)
    (h : ∀ j ≤ m, |A j| ≤ T*|B j|) (hb : ∀ j ≤ m, B j ≠ 0)
    (hr : ∀ j < m, |B (j+1)| ≤ N*|B j|) :
    ∑ j ∈ range (m+1), (A j+B j*x)*z^(m-j) ≠ 0 := by
  apply dominantSum80
  · rw [Nat.sub_self,pow_zero,mul_one]
    have hpos := mul_pos (abs_pos.mpr (hb m le_rfl)) (show 0<x by linarith)
    linarith only [hpos,(pairedAbs80 hx hT (h m le_rfl)).1]
  · intro j hj
    have H := pairedStep80 hx hT hz hN (h j hj.le) (h (j+1) hj) (hb j hj.le) (hr j hj)
    have hz0 : 0 < |z| := by linarith
    rw [abs_mul,abs_mul,abs_pow,abs_pow,show m-j=1+(m-(j+1)) by omega,pow_add,pow_one,
      ←mul_assoc, ←mul_assoc]
    exact mul_lt_mul_of_pos_right H (pow_pos hz0 _)

private theorem pairIndices80 (u m j : ℕ) (hu : 3≤u) (hj : j≤m) :
    u*j+2 ≤ u*m+2 ∧ u*j ∉ pairHoles80 u m ∧ u*j+2 ∉ pairHoles80 u m := by
  refine ⟨Nat.add_le_add_right (Nat.mul_le_mul_left u hj) _,?_,?_⟩
  · intro H
    exact (mem_filter.mp H).2.1 (Nat.mul_mod_right u j)
  · intro H
    apply (mem_filter.mp H).2.2
    rw [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hu]

/-- The gap within a row is two, while two consecutive leading
    coefficients are u indices apart. No upper bound on u is required. -/
theorem pair_ne_sharp80 (u m : ℕ) (x z : ℤ) (hu : 3≤u)
    (hx : (4:ℤ)*(u*m+2:ℕ)^2 < x) (hz : (8:ℤ)*(u*m+2:ℕ)^u < |z|) :
    pair80 u m x z ≠ 0 := by
  let K := u*m+2
  let S := pairHoles80 u m
  have hs : S ⊆ range (K+1) := filter_subset _ _
  have hx' : 4*(K:ℤ)^2 < x := by exact_mod_cast hx
  have hz' : 8*(K:ℤ)^u < |z| := by exact_mod_cast hz
  have hk : 0 < K := by unfold K; omega
  apply pairedSeries80 m (fun j => coeff79 K S (u*j)) (fun j => coeff79 K S (u*j+2))
    hx' (by positivity) hz' (by positivity)
  · intro j hj
    obtain ⟨hl,ha,hb⟩ := pairIndices80 u m j hu hj
    have H := ratioSharp80 K (u*j) (u*j+2) S (by unfold K; omega) hl ha hb hs
    rwa [show u*j-(u*j+2)+(u*j+2-u*j)=2 by omega] at H
  · intro j hj
    obtain ⟨hl,_,hb⟩ := pairIndices80 u m j hu hj
    exact coeff_ne80 K (u*j+2) S hl hb
  · intro j hj
    obtain ⟨hl,_,hb⟩ := pairIndices80 u m j hu hj.le
    obtain ⟨hl',_,hb'⟩ := pairIndices80 u m (j+1) hu hj
    have H := ratioSharp80 K (u*(j+1)+2) (u*j+2) S hl' hl hb' hb hs
    rwa [show u*(j+1)+2-(u*j+2)+(u*j+2-(u*(j+1)+2))=u by rw [Nat.mul_succ]; omega] at H

theorem pair_ne_general80 (u m : ℕ) (x z : ℤ) (hu : 3≤u)
    (hx : (4:ℤ)*(u*m+2:ℕ)^6 < x) (hz : (8:ℤ)*(u*m+2:ℕ)^(3*u) < |z|) :
    pair80 u m x z ≠ 0 := by
  have hk : (1:ℤ) ≤ ↑(u*m+2:ℕ) := by omega
  apply pair_ne_sharp80 u m x z hu
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk (show 2≤6 by decide)) (by norm_num)) hx
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk (show u≤3*u by omega)) (by norm_num)) hz

theorem pair_ne80 (u m : ℕ) (x z : ℤ) (hu : 3≤u) (hu' : u≤33)
    (hx : (4:ℤ)*(u*m+2:ℕ)^6 < x) (hz : (8:ℤ)*(u*m+2:ℕ)^99 < |z|) :
    pair80 u m x z ≠ 0 := by
  have hk : (1:ℤ) ≤ ↑(u*m+2:ℕ) := by omega
  apply pair_ne_general80 u m x z hu hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hk (show 3*u≤99 by omega)) (by norm_num)) hz

end Stage80

#print axioms Stage80.pair_ne_sharp80
#print axioms Stage80.pair_ne_general80
#print axioms Stage80.pair_ne80
