import Val29
namespace Cubic850.N29
open Finset Matrix
variable {p : ℕ} [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem diffVal_diag {ι : Type*} (a : ι → ℕ) (i : ι) : diffVal p a i i = 0 := by
  simp [diffVal]

theorem vandVal_full {M : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a) :
    2*padicValNat p (Matrix.vandermonde fun i => (a i:ℤ)).det.natAbs =
      ∑ i : Fin M, ∑ j : Fin M, diffVal p a i j := by
  rw [vandVal a ha]
  apply sum_congr rfl
  intro i _
  rw [←sum_erase_add _ _ (mem_univ i),diffVal_diag,add_zero]

/-- Every residue class contributes its own scaled Vandermonde and its
factorial divisibility, no assumption of balanced residue populations. -/
theorem singleResidue {M : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a)
    (hr : ∀ i j, a i % p = a j % p) :
    M*(M-1)+2*(∑ i : Fin M,padicValNat p i.val.factorial) ≤
      ∑ i : Fin M,∑ j : Fin M,diffVal p a i j := by
  classical
  let b := fun i : Fin M => a i/p
  have hb : Function.Injective b := by
    intro i j h
    apply ha
    have hh := Nat.mod_add_div (a i) p
    have hh' := Nat.mod_add_div (a j) p
    change a i/p = a j/p at h
    rw [hr i j,h] at hh
    omega
  have hid (i : Fin M) : (∑ j : Fin M,diffVal p a i j) =
      (M-1)+(∑ j : Fin M,diffVal p b i j) := by
    rw [←sum_erase_add _ _ (mem_univ i),diffVal_diag,add_zero,
        ←sum_erase_add _ _ (mem_univ i),diffVal_diag,add_zero]
    have h : (∑ j ∈ univ.erase i,diffVal p a i j) =
        ∑ j ∈ univ.erase i,(1+diffVal p b i j) := by
      apply sum_congr rfl
      intro j hj
      exact diffVal_div a ha i j (mem_erase.mp hj).1.symm (hr i j)
    rw [sum_add_distrib] at h
    simpa [sum_const,card_erase_of_mem (mem_univ i)] using h
  simp_rw [hid,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←vandVal_full b hb]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (val_factorialDvd b hb)) _

/-- Fiber sizes for a finite residue assignment. -/
noncomputable def fiberSize {M R : ℕ} (r : Fin M → Fin R) (k : Fin R) : ℕ := by
  classical
  exact Fintype.card {i // r i = k}

theorem partitionVal {M R : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a)
    (r : Fin M → Fin R) (hr : ∀ i j,r i = r j → a i % p = a j % p) :
    (∑ k : Fin R, ((fiberSize r k)*(fiberSize r k-1)+
      2*(∑ i : Fin (fiberSize r k),padicValNat p i.val.factorial))) ≤
      2*padicValNat p (Matrix.vandermonde fun i => (a i:ℤ)).det.natAbs := by
  classical
  rw [vandVal_full a ha]
  let sz := fiberSize r
  have hblock (k : Fin R) :
      sz k*(sz k-1)+2*(∑ i : Fin (sz k),padicValNat p i.val.factorial) ≤
        ∑ i : {i // r i = k},∑ j : {i // r i = k},diffVal p a i.val j.val := by
    let e : Fin (sz k) ≃ {i // r i = k} := (Fintype.equivFin _).symm
    let b := fun i : Fin (sz k) => a (e i).val
    have hb : Function.Injective b := fun i j h => e.injective (Subtype.ext (ha h))
    have hb' (i j : Fin (sz k)) : b i % p = b j % p :=
      hr _ _ ((e i).property.trans (e j).property.symm)
    have h := singleResidue b hb hb'
    change _ ≤ ∑ i : Fin (sz k),∑ j : Fin (sz k),diffVal p a (e i).val (e j).val at h
    refine h.trans_eq ?_
    calc
      (∑ i : Fin (sz k),∑ j : Fin (sz k),diffVal p a (e i).val (e j).val) =
        ∑ i : Fin (sz k),∑ j : {i // r i = k},diffVal p a (e i).val j.val := by
          apply sum_congr rfl
          intro i _
          exact e.sum_comp (fun j => diffVal p a (e i).val j.val)
      _ = _ := e.sum_comp (fun i => ∑ j : {i // r i = k}, diffVal p a i.val j.val)
  refine le_trans (sum_le_sum (fun k (hk : k ∈ univ) => hblock k)) ?_
  have hsum (k : Fin R) (i : {i // r i = k}) :
      (∑ j : {i // r i = k},diffVal p a i.val j.val) ≤
      ∑ j : Fin M,diffVal p a i.val j := by
    rw [← Finset.sum_subtype (univ.filter (fun j => r j = k))
      (fun j => by simp) (fun j => diffVal p a i.val j)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  refine le_trans (sum_le_sum (fun k (_ : k ∈ univ) =>
    sum_le_sum (fun i (_ : i ∈ univ) => hsum k i))) ?_
  apply le_of_eq
  have hh (k : Fin R) : (∑ i ∈ univ.filter (fun j => r j = k),∑ j,diffVal p a i j) =
      (∑ i : {i // r i = k},∑ j,diffVal p a i.val j) :=
    Finset.sum_subtype _ (fun j => by simp) _
  simp_rw [← hh]
  exact Finset.sum_fiberwise univ r (fun i => ∑ j,diffVal p a i j)

end Cubic850.N29
#print axioms Cubic850.N29.partitionVal
