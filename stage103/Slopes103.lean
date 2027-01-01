import Right102

/-! Quantitative separation of two individual multiplicity ratios.
The proof uses integer arithmetic even when the ratios are nonintegral. -/
namespace Stage103
open Stage98 Stage99 Stage102
set_option maxHeartbeats 1500000

/-- Splitting at the weighted mean expresses the width as one
determinant of the aggregate masses, with no division. -/
theorem splitWidth103 (S : Finset ℕ) (w : ℕ → ℕ) (X Y : ℕ) :
    ∃ H K : Finset ℕ, H⊆S ∧ K⊆S ∧ (∀ p∈H, p∉K) ∧
      mass99 S w X = mass99 H w X + mass99 K w X ∧
      mass99 S w Y = mass99 H w Y + mass99 K w Y ∧
      width99 S w X Y + mass99 H w X * mass99 K w Y =
        mass99 H w Y * mass99 K w X := by
  let A := mass99 S w X
  let B := mass99 S w Y
  let good := fun p => B*X.factorization p < A*Y.factorization p
  letI : DecidablePred good := fun p => Nat.decLt _ _
  let H := S.filter good
  let K := S.filter (fun p => ¬ good p)
  have hsplit (Z : ℕ) : mass99 S w Z = mass99 H w Z + mass99 K w Z :=
    (Finset.sum_filter_add_sum_filter_not S good (fun p => w p*Z.factorization p)).symm
  refine ⟨H,K,Finset.filter_subset _ _,Finset.filter_subset _ _,?_,hsplit X,hsplit Y,?_⟩
  · intro p hp hq
    exact (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
  have hh : width99 S w X Y + B*mass99 H w X = A*mass99 H w Y := by
    change (∑ p ∈ S, w p*(A*Y.factorization p - B*X.factorization p)) +
      B*(∑ p ∈ S with good p, w p*X.factorization p) =
      A*(∑ p ∈ S with good p, w p*Y.factorization p)
    rw [Finset.sum_filter,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : good p
    · rw [if_pos h,if_pos h,mul_left_comm B (w p),mul_left_comm A (w p),
        ←mul_add,Nat.sub_add_cancel (le_of_lt h)]
    rw [if_neg h,if_neg h,Nat.sub_eq_zero_of_le (le_of_not_gt h)]
    simp
  unfold A B at hh
  rw [hsplit X,hsplit Y,add_mul,add_mul,
    mul_comm (mass99 H w Y) (mass99 H w X),mul_comm (mass99 K w Y) (mass99 H w X),
    mul_comm (mass99 K w X) (mass99 H w Y)] at hh
  omega


private theorem sumStrict103 {H K : Finset ℕ} {w : ℕ → ℕ} {X Y N D : ℕ}
    (hH : H.Nonempty) (hK : K.Nonempty)
    (hu : ∀ p∈H, 0<w p) (hv : ∀ q∈K, 0<w q)
    (h : ∀ p∈H, ∀ q∈K, D*Y.factorization p*X.factorization q <
      N*X.factorization p*X.factorization q + D*X.factorization p*Y.factorization q) :
    D*mass99 H w Y*mass99 K w X <
      N*mass99 H w X*mass99 K w X + D*mass99 H w X*mass99 K w Y := by
  have point (p : ℕ) (hp : p∈H) :
      D*Y.factorization p*mass99 K w X <
        N*X.factorization p*mass99 K w X + D*X.factorization p*mass99 K w Y := by
    unfold mass99
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_lt_sum_of_nonempty hK
    intro q hq
    have hh := Nat.mul_lt_mul_of_pos_left (h p hp q hq) (hv q hq)
    rw [mul_add,mul_left_comm (w q),mul_left_comm (w q),mul_left_comm (w q)] at hh
    exact hh
  change D*(∑ p ∈ H, w p*Y.factorization p)*mass99 K w X <
    N*(∑ p ∈ H, w p*X.factorization p)*mass99 K w X +
    D*(∑ p ∈ H, w p*X.factorization p)*mass99 K w Y
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,
    ←Finset.sum_add_distrib]
  apply Finset.sum_lt_sum_of_nonempty hH
  intro p hp
  have hh := Nat.mul_lt_mul_of_pos_left (point p hp) (hu p hp)
  rw [mul_add,←mul_assoc,←mul_assoc,←mul_assoc] at hh
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

private theorem product103 (u v : ℕ) : 4*u*v ≤ (u+v)^2 := by
  have hh : 4*(u:ℤ)*v ≤ ((u:ℤ)+v)^2 := by nlinarith [sq_nonneg ((u:ℤ)-v)]
  exact_mod_cast hh

/-- A lower bound on the width forces an individual pair of separated
slopes. The positive weights need not be logarithms. -/
theorem slopePair103 {S : Finset ℕ} {w : ℕ → ℕ} {X Y L C : ℕ}
    (hw : ∀ p∈S, 0<w p) (hl : 0<L) (h : L^2≤C*width99 S w X Y) :
    let A := mass99 S w X
    let a := X.factorization
    let b := Y.factorization
    ∃ p q : ℕ, p∈S ∧ q∈S ∧ p≠q ∧
      4*L^2*a p*a q + C*A^2*a p*b q ≤ C*A^2*b p*a q := by
  obtain ⟨H,K,hh,hk,hd,hs,_,he⟩ := splitWidth103 S w X Y
  have hW : 0<width99 S w X Y := Nat.pos_of_ne_zero (by
    intro ht
    rw [ht,mul_zero] at h
    have := Nat.pow_pos (n:=2) hl
    omega)
  have ht : 0<mass99 H w Y * mass99 K w X := by omega
  have hu : H.Nonempty := Finset.nonempty_of_sum_ne_zero
    (show mass99 H w Y ≠ 0 by intro h0; rw [h0,zero_mul] at ht; omega)
  have hv : K.Nonempty := Finset.nonempty_of_sum_ne_zero
    (show mass99 K w X ≠ 0 by intro h0; rw [h0,mul_zero] at ht; omega)
  let A := mass99 S w X
  have hb : 4*L^2*mass99 H w X*mass99 K w X ≤ C*A^2*width99 S w X Y := by
    calc
      _ = L^2*(4*mass99 H w X*mass99 K w X) := by ring
      _ ≤ C*width99 S w X Y * A^2 :=
        Nat.mul_le_mul h (by unfold A; rw [hs]; exact product103 _ _)
      _ = _ := by ring
  dsimp only
  by_contra hn
  have hall (p : ℕ) (hp : p∈H) (q : ℕ) (hq : q∈K) :
      C*A^2*Y.factorization p*X.factorization q <
        4*L^2*X.factorization p*X.factorization q + C*A^2*X.factorization p*Y.factorization q :=
    lt_of_not_ge (fun hle => hn ⟨p,q,hh hp,hk hq,by rintro rfl; exact hd p hp hq,hle⟩)
  have hlt := sumStrict103 (w:=w) hu hv (fun p hp => hw p (hh hp))
    (fun p hp => hw p (hk hp)) hall
  rw [mul_assoc (C*A^2),←he,mul_add,←mul_assoc (C*A^2) (mass99 H w X)] at hlt
  exact not_lt_of_ge hb ((add_lt_add_iff_right _).mp hlt)


/-- For every position, at every positive integer precision, two primes
in the common support have distinct multiplicity ratios. The inequality
is the lower bound 4 L² / (C A²) after clearing denominators. -/
theorem slopes103 {x y i k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hk : 0<k) :
    let S := (y+i).primeFactors
    let A := mass99 S (fun p => bits99 p k) (x+i)
    let L := bits99 (window99 x y i) k
    let C := if i=2 then 2 else 4
    let a := (x+i).factorization
    let b := (y+i).factorization
    ∃ p q : ℕ, p∈S ∧ q∈S ∧ p≠q ∧
      4*L^2*a p*a q + C*A^2*a p*b q ≤ C*A^2*b p*a q := by
  have hw : (bits99 (window99 x y i) k)^2 ≤ (if i=2 then 2 else 4)*rowWidth99 x y i k := by
    split
    · subst i
      exact rightBound102 hx hxy hs hk
    exact windowBound102 hx hxy hs hi hk
  unfold rowWidth99 at hw
  exact slopePair103 (fun _ _ => Nat.succ_pos _) (Nat.succ_pos _) hw

end Stage103
