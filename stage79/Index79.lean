import Coeff79

namespace Stage79
open Finset
set_option maxHeartbeats 1500000

def holes79 (u m r : ℕ) := (range (u*m+r)).filter (fun k => r ≤ k%u)

def rect79 (u m r : ℕ) (x y : ℤ) : ℤ :=
  ∑ j ∈ range (m+1), ∑ i ∈ range r,
    coeff79 (u*m+r-1) (holes79 u m r) (u*j+i) * x^i * y^(m-j)

/-- Partition the initial segment into m complete blocks plus a last
    partial block. Only the first r positions in each block contribute. -/
theorem blocks79 {G : Type*} [AddCommMonoid G] (f : ℕ → G) (u m r : ℕ)
    (hru : r<u) :
    ∑ k ∈ range (u*m+r), (if k%u < r then f k else 0) =
      ∑ j ∈ range (m+1), ∑ i ∈ range r, f (u*j+i) := by
  have H (j : ℕ) (i : ℕ) (hi : i < u) : (u*j+i)%u=i := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  have hfull (n : ℕ) :
      ∑ k ∈ range (u*n), (if k%u < r then f k else 0) =
        ∑ j ∈ range n, ∑ i ∈ range r, f (u*j+i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
      congr 1
      have hh : ∑ i ∈ range u, (if (u*n+i)%u < r then f (u*n+i) else 0) =
          ∑ i ∈ range u, (if i < r then f (u*n+i) else 0) := by
        apply sum_congr rfl
        intro i hi
        rw [H _ _ (mem_range.mp hi)]
      rw [hh, ← sum_filter]
      have hset : (range u).filter (fun i => i < r) = range r := by
        ext i
        simp only [mem_filter,mem_range]
        omega
      rw [hset]
  rw [sum_range_add,hfull,sum_range_succ]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hir := mem_range.mp hi
  rw [H _ _ (hir.trans hru),if_pos hir]

theorem holesCard79 (u m r : ℕ) (hru : r<u) :
    (holes79 u m r).card = (u-r)*m := by
  have hs : ∑ k ∈ range (u*m+r), (if k%u < r then 1 else 0 : ℕ) +
      (holes79 u m r).card = u*m+r := by
    unfold holes79
    rw [← Nat.cast_id ((range (u*m+r)).filter (fun k => r ≤ k%u)).card,
      ← sum_boole (R:=ℕ), ← sum_add_distrib]
    calc
      _ = ∑ _k ∈ range (u*m+r), (1:ℕ) := by
        apply sum_congr rfl
        intro k _
        split_ifs <;> omega
      _ = _ := by simp
  rw [blocks79 (fun _ => (1:ℕ)) u m r hru] at hs
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at hs
  rw [Nat.sub_mul]
  rw [Nat.add_mul, Nat.mul_comm m r,one_mul] at hs
  omega

theorem support79 (u m r : ℕ) (hr : 0<r) (hru : r<u) :
    (u*m+r-1) - (holes79 u m r).card = r*(m+1)-1 := by
  rw [holesCard79 _ _ _ hru, Nat.sub_mul, Nat.mul_succ]
  have hle := Nat.mul_le_mul_right m hru.le
  omega

theorem retain79 (u m r : ℕ) (hr : 0<r) (hru : r<u) (f : ℕ → ℤ) :
    ∑ k ∈ range (u*m+r-1+1), coeff79 (u*m+r-1) (holes79 u m r) k * f k =
    ∑ j ∈ range (m+1), ∑ i ∈ range r,
      coeff79 (u*m+r-1) (holes79 u m r) (u*j+i) * f (u*j+i) := by
  rw [show u*m+r-1+1=u*m+r by omega, ← blocks79
    (fun k => coeff79 (u*m+r-1) (holes79 u m r) k * f k) u m r hru]
  apply sum_congr rfl
  intro k hk
  by_cases H : k%u < r
  · rw [if_pos H]
  · have hh : k ∈ holes79 u m r := mem_filter.mpr ⟨hk,le_of_not_gt H⟩
    rw [if_neg H,coeff79,prod_eq_zero hh (sub_self _),mul_zero,zero_mul]

end Stage79
#print axioms Stage79.holesCard79
#print axioms Stage79.support79
#print axioms Stage79.retain79
