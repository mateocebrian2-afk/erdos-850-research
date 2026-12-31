import Depth36
namespace Cubic850.N29
open Finset Matrix
variable {p : ℕ} [Fact p.Prime]
set_option linter.unusedSectionVars false
theorem quotient_inj {M : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a)
    (hr : ∀ i j,a i % p = a j % p) :
    Function.Injective (fun i => a i/p) := by
     intro i j h
     apply ha
     have hh := Nat.mod_add_div (a i) p
     have hh' := Nat.mod_add_div (a j) p
     change a i/p = a j/p at h
     rw [hr i j,h] at hh
     omega
theorem quotient_sum {M : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a)
    (hr : ∀ i j,a i % p = a j % p) :
    (∑ i : Fin M,∑ j : Fin M,diffVal p a i j) =
      M*(M-1)+(∑ i : Fin M,∑ j : Fin M,diffVal p (fun k => a k/p) i j) := by
   classical
   have hid (i : Fin M) : (∑ j : Fin M,diffVal p a i j) =
       (M-1)+(∑ j : Fin M,diffVal p (fun k => a k/p) i j) := by
     rw [←sum_erase_add _ _ (mem_univ i),diffVal_diag,add_zero,
         ←sum_erase_add _ _ (mem_univ i),diffVal_diag,add_zero]
     have h : (∑ j ∈ univ.erase i,diffVal p a i j) =
         ∑ j ∈ univ.erase i,(1+diffVal p (fun k => a k/p) i j) := by
       apply sum_congr rfl
       intro j hj
       exact diffVal_div a ha i j (mem_erase.mp hj).1.symm (hr i j)
     rw [sum_add_distrib] at h
     simpa [sum_const,card_erase_of_mem (mem_univ i)] using h
   simp_rw [hid,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   simp
/-- The second level is counted within each first-level residue class. -/
noncomputable def fineSize {M R S : ℕ} (r : Fin M → Fin R) (s : Fin M → Fin S)
    (k : Fin R) (v : Fin S) : ℕ := by
  classical
  exact Fintype.card {i : {j // r j = k} // s i.val = v}

theorem fineSize_eq {M R S : ℕ} (r : Fin M → Fin R) (s : Fin M → Fin S)
    (k : Fin R) (v : Fin S) :
    fiberSize (fun i : Fin (fiberSize r k) => s ((Fintype.equivFin {j // r j=k}).symm i).val) v =
      fineSize r s k v := by
  classical
  unfold fiberSize fineSize
  exact Fintype.card_congr
    { toFun := fun i => ⟨(Fintype.equivFin {j // r j=k}).symm i.val,i.property⟩
      invFun := fun i => ⟨Fintype.equivFin {j // r j=k} i.val,by simpa using i.property⟩
      left_inv := fun i => by simp
      right_inv := fun i => by simp }

theorem nestedVal {M R S : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a)
    (r : Fin M → Fin R) (s : Fin M → Fin S)
    (hr : ∀ i j,r i = r j → a i % p = a j % p)
    (hs : ∀ i j,r i = r j → s i = s j → a i % p^2 = a j % p^2) :
    (∑ k : Fin R, (fiberSize r k*(fiberSize r k-1) +
      ∑ v : Fin S,reward p (fineSize r s k v))) ≤
      2*padicValNat p (Matrix.vandermonde fun i => (a i:ℤ)).det.natAbs := by
  classical
  rw [vandVal_full a ha]
  let sz := fiberSize r
  have hblock (k : Fin R) :
      sz k*(sz k-1)+(∑ v : Fin S,reward p (fineSize r s k v)) ≤
        ∑ i : {i // r i = k},∑ j : {i // r i = k},diffVal p a i.val j.val := by
    let e : Fin (sz k) ≃ {i // r i = k} := (Fintype.equivFin _).symm
    let b := fun i : Fin (sz k) => a (e i).val
    have hb : Function.Injective b := fun i j h => e.injective (Subtype.ext (ha h))
    have hb' (i j : Fin (sz k)) : b i % p = b j % p :=
      hr _ _ ((e i).property.trans (e j).property.symm)
    let w := fun i : Fin (sz k) => s (e i).val
    let z := fun i : Fin (sz k) => b i/p
    have hz : Function.Injective z := quotient_inj b hb hb'
    have hzs (i j : Fin (sz k)) (h : w i = w j) : z i % p = z j % p := by
      have hh := hs (e i).val (e j).val ((e i).property.trans (e j).property.symm) h
      rw [pow_two] at hh
      simpa only [Nat.mod_mul_right_div_self,b,z] using congrArg (fun x : ℕ => x/p) hh
    have H := partitionVal (p:=p) z hz w hzs
    rw [vandVal_full z hz] at H
    change (∑ v : Fin S,reward p (fiberSize w v)) ≤ _ at H
    have He (v : Fin S) : fiberSize w v = fineSize r s k v := fineSize_eq r s k v
    simp_rw [He] at H
    have hh := Nat.add_le_add_left H (sz k*(sz k-1))
    rw [←quotient_sum b hb hb'] at hh
    refine hh.trans_eq ?_
    change (∑ i : Fin (sz k),∑ j : Fin (sz k),diffVal p a (e i).val (e j).val) = _
    calc
      _ = ∑ i : Fin (sz k),∑ j : {i // r i = k},diffVal p a (e i).val j.val := by
        apply sum_congr rfl
        intro i _
        exact e.sum_comp (fun j => diffVal p a (e i).val j.val)
      _ = _ := e.sum_comp (fun i => ∑ j : {i // r i = k},diffVal p a i.val j.val)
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
#print axioms Cubic850.N29.nestedVal
