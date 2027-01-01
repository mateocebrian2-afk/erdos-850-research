import PairDef80
import Divides79
import Size79

namespace Stage80
open Finset Stage79
set_option maxHeartbeats 1500000

/-- Two retained columns per block, even in the final partial block. -/
theorem pairBlocks80 {G : Type*} [AddCommMonoid G] (f : ℕ → G) (u m : ℕ) (hu : 3≤u) :
    ∑ k ∈ range (u*m+3), (if k%u=0 ∨ k%u=2 then f k else 0) =
      ∑ j ∈ range (m+1), (f (u*j) + f (u*j+2)) := by
  have row (j n : ℕ) (hn : 3≤n) (hn' : n≤u) :
      ∑ i ∈ range n, (if (u*j+i)%u=0 ∨ (u*j+i)%u=2 then f (u*j+i) else 0) =
        f (u*j) + f (u*j+2) := by
    rw [←sum_filter]
    have hset : (range n).filter (fun i => (u*j+i)%u=0 ∨ (u*j+i)%u=2) = {0,2} := by
      ext i
      simp only [mem_filter,mem_range,mem_insert,mem_singleton,Nat.mul_add_mod]
      by_cases hi : i<n
      · rw [Nat.mod_eq_of_lt (hi.trans_le hn')]
        omega
      · omega
    rw [hset]
    simp
  have full (n : ℕ) :
      ∑ k ∈ range (u*n), (if k%u=0 ∨ k%u=2 then f k else 0) =
        ∑ j ∈ range n, (f (u*j) + f (u*j+2)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,row n u hu le_rfl]
  rw [sum_range_add,full,row m 3 le_rfl hu,sum_range_succ]

theorem pairSupport80 (u m : ℕ) (hu : 3≤u) :
    u*m+2 - (pairHoles80 u m).card = 2*m+1 := by
  have hs : ∑ k ∈ range (u*m+3), (if k%u=0 ∨ k%u=2 then 1 else 0 : ℕ) +
      (pairHoles80 u m).card = u*m+3 := by
    unfold pairHoles80
    rw [← Nat.cast_id ((range (u*m+3)).filter (fun k => k%u ≠ 0 ∧ k%u ≠ 2)).card,
      ← sum_boole (R:=ℕ), ← sum_add_distrib]
    calc
      _ = ∑ _k ∈ range (u*m+3), (1:ℕ) := by
        apply sum_congr rfl
        intro k _
        split_ifs <;> omega
      _ = _ := by simp
  rw [pairBlocks80 (fun _ => (1:ℕ)) u m hu] at hs
  simp only [sum_const,card_range,smul_eq_mul] at hs
  omega

private theorem pairRetain80 (u m : ℕ) (hu : 3≤u) (R : ℤ) :
    let a := coeff79 (u*m+2) (pairHoles80 u m)
    ∑ k ∈ range (u*m+2+1), a k * R^k =
    ∑ j ∈ range (m+1), (a (u*j) * R^(u*j) + a (u*j+2) * R^(u*j+2)) := by
  intro a
  rw [←pairBlocks80 (fun k => a k * R^k) u m hu]
  apply sum_congr rfl
  intro k hk
  by_cases H : k%u=0 ∨ k%u=2
  · rw [if_pos H]
  · have hh : k ∈ pairHoles80 u m := mem_filter.mpr ⟨hk,not_or.mp H⟩
    unfold a
    rw [if_neg H,coeff79,prod_eq_zero hh (sub_self _),mul_zero,zero_mul]

/-- At the two retained residues, R^2 may be replaced by x after
    multiplication by R^(um). The latter is a unit modulo p^d. -/
theorem pairDiv80 (p b d u m : ℕ) (x z R : ℤ)
    (hp : p.Prime) (hb : 0<b) (hu : 3≤u) (hd : d≤(2*m+1)*b)
    (hR : (p:ℤ)^b ∣ R-1) (hx : R^2 ≡ x [ZMOD (p:ℤ)^d])
    (hz : R^u*z ≡ 1 [ZMOD (p:ℤ)^d]) : (p:ℤ)^d ∣ pair80 u m x z := by
  let a := coeff79 (u*m+2) (pairHoles80 u m)
  have H := moments79 (u*m+2) (pairHoles80 u m) R
  rw [pairSupport80 u m hu,pairRetain80 u m hu R] at H
  have hpow := pow_dvd_pow (p:ℤ) hd
  rw [Nat.mul_comm (2*m+1),pow_mul] at hpow
  have hn := hpow.trans ((pow_dvd_pow_of_dvd hR (2*m+1)).trans H)
  have hc : R^(u*m)*pair80 u m x z ≡
      ∑ j ∈ range (m+1), (a (u*j) * R^(u*j) + a (u*j+2) * R^(u*j+2))
        [ZMOD (p:ℤ)^d] := by
    unfold pair80
    rw [mul_sum]
    apply sumCong79
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have h0 := liftRow79 hj' hz (a (u*j)) 0
    rw [pow_zero,mul_one,Nat.add_zero] at h0
    have h2 := liftRow79 hj' hz (a (u*j+2)) 2
    have h2' := (((hx.symm.mul_left (a (u*j+2))).mul_right (z^(m-j))).mul_left
      (R^(u*m))).trans h2
    rw [add_mul,mul_add]
    exact h0.add h2'
  have hpI := Nat.prime_iff_prime_int.mp hp
  have hnot : ¬ (p:ℤ) ∣ R^(u*m) := by
    intro H'
    have h1 := hpI.dvd_of_dvd_pow H'
    have h2 := (dvd_pow_self _ hb.ne').trans hR
    apply hpI.not_dvd_one
    simpa using dvd_sub h1 h2
  exact hpI.pow_dvd_of_dvd_mul_left _ hnot
    (Int.modEq_zero_iff_dvd.mp (hc.trans (Int.modEq_zero_iff_dvd.mpr hn)))

/-- The factor K in the coefficient bound occurs once per missing index. -/
theorem pairSizeExact80 (u m : ℕ) (x z : ℤ) (hu : 3≤u) (hx : 1≤x) (hz : 1≤|z|) :
    let K := u*m+2
    |pair80 u m x z| ≤ (2:ℤ)^K * (K:ℤ)^(pairHoles80 u m).card * x * |z|^m := by
  intro K
  let A := pairHoles80 u m
  let a := coeff79 K A
  have hx0 : 0≤x := by omega
  have hmass : (∑ j ∈ range (m+1), (|a (u*j)| + |a (u*j+2)|)) ≤
      (2:ℤ)^K * (K:ℤ)^A.card := by
    rw [←pairBlocks80 (fun k => |a k|) u m hu]
    refine le_trans ?_ (mass79 K A (filter_subset _ _))
    apply sum_le_sum
    intro k _
    split
    · exact le_rfl
    · exact abs_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmass hx0)
    (show 0≤|z|^m by positivity))
  unfold pair80
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_pow,add_mul]
  apply mul_le_mul _ (pow_le_pow_right₀ hz (Nat.sub_le m j)) (by positivity) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hx0]
  exact add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) hx) _

theorem pairSize80 (u m : ℕ) (x z : ℤ) (hu : 3≤u) (hx : 1≤x) (hz : 1≤|z|) :
    let K := u*m+2
    |pair80 u m x z| ≤ (2:ℤ)^K * (K:ℤ)^K * x * |z|^m := by
  intro K
  have hc : (pairHoles80 u m).card ≤ K := by
    have := pairSupport80 u m hu
    unfold K
    omega
  have hx0 : 0≤x := by omega
  refine (pairSizeExact80 u m x z hu hx hz).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℤ)≤K by unfold K; omega) hc)
      (by positivity)) hx0) (by positivity)

end Stage80

#print axioms Stage80.pairDiv80
#print axioms Stage80.pairSizeExact80
#print axioms Stage80.pairSize80
