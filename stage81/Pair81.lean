import Pair80
import Dominant80

namespace Stage81
open Finset Stage79 Stage80
set_option maxHeartbeats 1500000

/-- Missing orders when retaining 0 and s modulo three. -/
def holes81 (s m : ℕ) :=
  (range (3*m+s+1)).filter (fun k => k%3 ≠ 0 ∧ k%3 ≠ s)

def pair81 (s m : ℕ) (x z : ℤ) :=
  ∑ j ∈ range (m+1),
    (coeff79 (3*m+s) (holes81 s m) (3*j) +
      coeff79 (3*m+s) (holes81 s m) (3*j+s)*x)*z^(m-j)

/-- Both retained residues are present even in the last partial block. -/
theorem pairBlocks81 {G : Type*} [AddCommMonoid G] (f : ℕ → G) (s m : ℕ) (hs : s=1 ∨ s=2) :
    ∑ k ∈ range (3*m+s+1), (if k%3=0 ∨ k%3=s then f k else 0) =
      ∑ j ∈ range (m+1), (f (3*j) + f (3*j+s)) := by
  have row (j n : ℕ) (hn : s+1≤n) (hn' : n≤3) :
      ∑ i ∈ range n, (if (3*j+i)%3=0 ∨ (3*j+i)%3=s then f (3*j+i) else 0) =
        f (3*j) + f (3*j+s) := by
    rw [←sum_filter]
    have hset : (range n).filter (fun i => (3*j+i)%3=0 ∨ (3*j+i)%3=s) = {0,s} := by
      ext i
      simp only [mem_filter,mem_range,mem_insert,mem_singleton,Nat.mul_add_mod]
      by_cases hi : i<n
      · rw [Nat.mod_eq_of_lt (hi.trans_le hn')]
        omega
      · omega
    rw [hset]
    have hs0 : 0 ≠ s := by omega
    simp [hs0]
  have full (n : ℕ) :
      ∑ k ∈ range (3*n), (if k%3=0 ∨ k%3=s then f k else 0) =
        ∑ j ∈ range n, (f (3*j) + f (3*j+s)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,row n 3 (by omega) le_rfl,sum_range_succ]
  rw [Nat.add_assoc,sum_range_add,full,row m (s+1) le_rfl (by omega),sum_range_succ]

theorem pairSupport81 (s m : ℕ) (hs : s=1 ∨ s=2) :
    3*m+s - (holes81 s m).card = 2*m+1 := by
  have H : ∑ k ∈ range (3*m+s+1), (if k%3=0 ∨ k%3=s then 1 else 0 : ℕ) +
      (holes81 s m).card = 3*m+s+1 := by
    unfold holes81
    rw [← Nat.cast_id ((range (3*m+s+1)).filter (fun k => k%3 ≠ 0 ∧ k%3 ≠ s)).card,
      ← sum_boole (R:=ℕ), ← sum_add_distrib]
    calc
      _ = ∑ _k ∈ range (3*m+s+1), (1:ℕ) := by
        apply sum_congr rfl
        intro k _
        split_ifs <;> omega
      _ = _ := by simp
  rw [pairBlocks81 (fun _ => (1:ℕ)) s m hs] at H
  simp only [sum_const,card_range,smul_eq_mul] at H
  omega

/-- At most m+1 omitted nodes can contribute factors of K. -/
theorem pairSize81 (s m : ℕ) (x z : ℤ) (hs : s=1 ∨ s=2) (hx : 1≤|x|) (hz : 1≤|z|) :
    let K := 3*m+s
    |pair81 s m x z| ≤ (2:ℤ)^K * (K:ℤ)^(m+1) * |x| * |z|^m := by
  intro K
  let A := holes81 s m
  let a := coeff79 K A
  have hc : A.card ≤ m+1 := by
    have H := pairSupport81 s m hs
    unfold A
    omega
  have hmass : (∑ j ∈ range (m+1), (|a (3*j)| + |a (3*j+s)|)) ≤
      (2:ℤ)^K * (K:ℤ)^(m+1) := by
    rw [←pairBlocks81 (fun k => |a k|) s m hs]
    refine le_trans ?_ ((mass79 K A (filter_subset _ _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℤ)≤K by unfold K; omega) hc)
        (by positivity)))
    apply sum_le_sum
    intro k _
    split
    · exact le_rfl
    · exact abs_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmass (abs_nonneg x))
    (show 0≤|z|^m by positivity))
  unfold pair81
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_pow,add_mul]
  apply mul_le_mul _ (pow_le_pow_right₀ hz (Nat.sub_le m j)) (by positivity) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) hx) _

/-- After adding row j the partial sum still has magnitude at least
    that of the last row, by the reverse triangle inequality. -/
private theorem dominantSum81 (m : ℕ) (f : ℕ → ℤ) (hf : 0 < |f m|)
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

private theorem pairedAbs81 {A B x T : ℤ} (hx : 4*T < |x|)
    (h : |A| ≤ T*|B|) :
    3*(|B| *|x|) ≤ 4*|A+B*x| ∧ 4*|A+B*x| ≤ 5*(|B| *|x|) := by
  have H := mul_le_mul_of_nonneg_right hx.le (abs_nonneg B)
  have hlo := abs_add_le (-A) (A+B*x)
  rw [neg_add_cancel_left,abs_neg,abs_mul] at hlo
  have hhi := abs_add_le A (B*x)
  rw [abs_mul] at hhi
  constructor <;> linarith only [h,H,hlo,hhi]

private theorem pairedStep81 {A B A' B' x z T N : ℤ}
    (hx : 4*T < |x|) (hT : 0 < T) (hz : 8*N < |z|) (hN : 0 < N)
    (h : |A| ≤ T*|B|) (h' : |A'| ≤ T*|B'|) (hb : B ≠ 0)
    (hr : |B'| ≤ N*|B|) :
    2*|A'+B'*x| < |A+B*x| *|z| := by
  have hx0 : 0 < |x| := by linarith
  have hbx : 0 < |B| *|x| := mul_pos (abs_pos.mpr hb) hx0
  linarith only [mul_le_mul_of_nonneg_right (pairedAbs81 hx h).1 (abs_nonneg z),
    (pairedAbs81 hx h').2, mul_le_mul_of_nonneg_right hr hx0.le,
    mul_lt_mul_of_pos_right hz hbx, mul_pos hN hbx]

private theorem pairedSeries81 (m : ℕ) (A B : ℕ → ℤ) {x z T N : ℤ}
    (hx : 4*T < |x|) (hT : 0 < T) (hz : 8*N < |z|) (hN : 0 < N)
    (h : ∀ j ≤ m, |A j| ≤ T*|B j|) (hb : ∀ j ≤ m, B j ≠ 0)
    (hr : ∀ j < m, |B (j+1)| ≤ N*|B j|) :
    ∑ j ∈ range (m+1), (A j+B j*x)*z^(m-j) ≠ 0 := by
  apply dominantSum81
  · rw [Nat.sub_self,pow_zero,mul_one]
    have hpos := mul_pos (abs_pos.mpr (hb m le_rfl)) (show 0 < |x| by linarith)
    linarith only [hpos,(pairedAbs81 hx (h m le_rfl)).1]
  · intro j hj
    have H := pairedStep81 hx hT hz hN (h j hj.le) (h (j+1) hj) (hb j hj.le) (hr j hj)
    have hz0 : 0 < |z| := by linarith
    rw [abs_mul,abs_mul,abs_pow,abs_pow,show m-j=1+(m-(j+1)) by omega,pow_add,pow_one,
      ←mul_assoc, ←mul_assoc]
    exact mul_lt_mul_of_pos_right H (pow_pos hz0 _)

private theorem pairIndices81 (s m j : ℕ) (hs : s=1 ∨ s=2) (hj : j≤m) :
    3*j+s ≤ 3*m+s ∧ 3*j ∉ holes81 s m ∧ 3*j+s ∉ holes81 s m := by
  refine ⟨by omega,?_,?_⟩
  · intro H
    exact (mem_filter.mp H).2.1 (Nat.mul_mod_right 3 j)
  · intro H
    apply (mem_filter.mp H).2.2
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : s<3)]

/-- The gap within a row is at most two and the leading nodes are
    three apart. The estimates allow either sign for both x and z. -/
theorem pair_ne81 (s m : ℕ) (x z : ℤ) (hs : s=1 ∨ s=2)
    (hx : (4:ℤ)*(3*m+s:ℕ)^2 < |x|) (hz : (8:ℤ)*(3*m+s:ℕ)^3 < |z|) :
    pair81 s m x z ≠ 0 := by
  let K := 3*m+s
  let S := holes81 s m
  have hsub : S ⊆ range (K+1) := filter_subset _ _
  have hx' : 4*(K:ℤ)^2 < |x| := hx
  have hz' : 8*(K:ℤ)^3 < |z| := hz
  have hk : 0 < K := by unfold K; omega
  apply pairedSeries81 m (fun j => coeff79 K S (3*j)) (fun j => coeff79 K S (3*j+s))
    hx' (by positivity) hz' (by positivity)
  · intro j hj
    obtain ⟨hl,ha,hb⟩ := pairIndices81 s m j hs hj
    have H := ratioSharp80 K (3*j) (3*j+s) S (by unfold K; omega) hl ha hb hsub
    exact H.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℤ) ≤ K by omega) (by omega)) (abs_nonneg _))
  · intro j hj
    obtain ⟨hl,_,hb⟩ := pairIndices81 s m j hs hj
    exact coeff_ne80 K (3*j+s) S hl hb
  · intro j hj
    obtain ⟨hl,_,hb⟩ := pairIndices81 s m j hs hj.le
    obtain ⟨hl',_,hb'⟩ := pairIndices81 s m (j+1) hs hj
    have H := ratioSharp80 K (3*(j+1)+s) (3*j+s) S hl' hl hb' hb hsub
    rwa [show 3*(j+1)+s-(3*j+s)+(3*j+s-(3*(j+1)+s))=3 by omega] at H

end Stage81

#print axioms Stage81.pairBlocks81
#print axioms Stage81.pairSupport81
#print axioms Stage81.pairSize81
#print axioms Stage81.pair_ne81
