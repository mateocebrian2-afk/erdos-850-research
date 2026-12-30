import Reticula30
namespace Cubic850.N31
open Finset N30
variable {N W : ℕ} {S : Fin W → ℕ}
set_option maxHeartbeats 1500000

/-- Swapping two assignments changes only the two corresponding terms. -/
theorem sumSwap {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ)
    (i j : ι) (hij : i ≠ j) :
    (∑ k,f k (Equiv.swap i j k)) + f i i + f j j =
      (∑ k,f k k) + f i j + f j i := by
  classical
  let T := (univ : Finset ι).erase i
  have hj : j ∈ T := by simp [T,hij.symm]
  have h (k : ι) (hk : k ∈ T.erase j) : Equiv.swap i j k = k := by
    have := mem_erase.mp hk
    have hki : k ≠ i := (mem_erase.mp this.2).1
    exact Equiv.swap_apply_of_ne_of_ne hki this.1
  have H := sum_congr (s₁:=T.erase j) rfl (fun k hk => congrArg (f k) (h k hk))
  have h1 := sum_erase_add (univ : Finset ι) (fun k => f k (Equiv.swap i j k)) (mem_univ i)
  have h2 := sum_erase_add (univ : Finset ι) (fun k => f k k) (mem_univ i)
  have h3 := sum_erase_add T (fun k => f k (Equiv.swap i j k)) hj
  have h4 := sum_erase_add T (fun k => f k k) hj
  change _ + _ = _ at h1 h2
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at h1 h3
  dsimp [T] at H h3 h4
  linarith only [H,h1,h2,h3,h4]

/-- Every minimizer of the transport cost is oppositely ordered,
including in the presence of ties. No sorting axiom is used. -/
theorem orderedMin (e : N27.Ix (N:=N) (S:=S)) (m : Fin N → ℕ)
    (υ : Equiv.Perm (Fin N)) (hmin : ∀ σ,dotAny e m υ ≤ dotAny e m σ)
    (i j : Fin N) (hk : (e (υ i)).1.val < (e (υ j)).1.val) :
    m j ≤ m i := by
  by_contra! h
  have hij : i ≠ j := by intro he;subst j;omega
  let f (i j : Fin N) : ℝ := (m i:ℝ)*(e (υ j)).1.val
  have H := sumSwap f i j hij
  have hσ := hmin ((Equiv.swap i j).trans υ)
  have he (σ : Equiv.Perm (Fin N)) :
      (dotAny e m σ:ℝ) = ∑ k,(m k:ℝ)*(e (σ k)).1.val := by simp [dotAny,Nat.cast_sum,Nat.cast_mul]
  have hσ' : (dotAny e m υ:ℝ) ≤ dotAny e m ((Equiv.swap i j).trans υ) := by exact_mod_cast hσ
  rw [he,he] at hσ'
  change (∑ k,f k k) ≤ ∑ k,f k (Equiv.swap i j k) at hσ'
  have H' : f i i+f j j ≤ f i j+f j i := by linarith only [H,hσ']
  have hp : (m i:ℝ) < m j := by exact_mod_cast h
  have hq : ((e (υ i)).1.val:ℝ) < (e (υ j)).1.val := by exact_mod_cast hk
  dsimp [f] at H'
  nlinarith only [H',mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)]

/-- Cardinality of a superlevel set of the row index is intrinsic to
the profile and does not depend on the assignment. -/
theorem rowCountAbove (e : N27.Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N)) (a : ℕ) :
    ((univ : Finset (Fin N)).filter (fun j => a ≤ (e (σ j)).1.val)).card =
      ∑ k : Fin W,if a ≤ k.val then S k else 0 := by
  classical
  rw [card_filter]
  have h := Momentos26.offsetSum e σ (fun k => if a ≤ k.val then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  exact_mod_cast h

/-- If the lower cut contains at most the high-row population, every
point strictly above the cut that is assigned to a high row is allowed,
but no point at or below the cut can be assigned a strictly lower row
unless it ties with a high-row point. The strict formulation avoids ties. -/
theorem cutLow (e : N27.Ix (N:=N) (S:=S)) (m : Fin N → ℕ)
    (υ : Equiv.Perm (Fin N)) (hmin : ∀ σ,dotAny e m υ ≤ dotAny e m σ)
    (a T : ℕ)
    (hcard : ((univ : Finset (Fin N)).filter (fun j => m j ≤ T)).card ≤
      ((univ : Finset (Fin N)).filter (fun j => a ≤ (e (υ j)).1.val)).card) :
    ∀ j,m j ≤ T → a ≤ (e (υ j)).1.val := by
  classical
  intro j hj
  by_contra! hlow
  let A := (univ : Finset (Fin N)).filter (fun j => m j ≤ T)
  let B := (univ : Finset (Fin N)).filter (fun j => a ≤ (e (υ j)).1.val)
  have hsub : B ⊆ A := by
    intro i hi
    have hh := orderedMin e m υ hmin j i (by have := (mem_filter.mp hi).2;omega)
    exact mem_filter.mpr ⟨mem_univ _,hh.trans hj⟩
  have hs : A ⊆ B := by rw [eq_of_subset_of_card_le hsub hcard]
  have := hs (mem_filter.mpr ⟨mem_univ j,hj⟩)
  exact (not_le_of_gt hlow) (mem_filter.mp this).2

/-- The dual upper cut gives the complementary implication. -/
theorem cutHigh (e : N27.Ix (N:=N) (S:=S)) (m : Fin N → ℕ)
    (υ : Equiv.Perm (Fin N)) (hmin : ∀ σ,dotAny e m υ ≤ dotAny e m σ)
    (a T : ℕ)
    (hcard : ((univ : Finset (Fin N)).filter (fun j => a ≤ (e (υ j)).1.val)).card ≤
      ((univ : Finset (Fin N)).filter (fun j => m j ≤ T)).card) :
    ∀ j,a ≤ (e (υ j)).1.val → m j ≤ T := by
  classical
  intro j hj
  by_contra! hhigh
  let A := (univ : Finset (Fin N)).filter (fun j => m j ≤ T)
  let B := (univ : Finset (Fin N)).filter (fun j => a ≤ (e (υ j)).1.val)
  have hsub : A ⊆ B := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! hh
    have he := orderedMin e m υ hmin i j (by omega)
    have := (mem_filter.mp hi).2
    omega
  have hs : B ⊆ A := by rw [eq_of_subset_of_card_le hsub hcard]
  have := hs (mem_filter.mpr ⟨mem_univ j,hj⟩)
  exact (not_le_of_gt hhigh) (mem_filter.mp this).2

end Cubic850.N31
#print axioms Cubic850.N31.orderedMin
#print axioms Cubic850.N31.cutLow
#print axioms Cubic850.N31.cutHigh
