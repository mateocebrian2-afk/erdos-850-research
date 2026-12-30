import VandInt29
namespace Cubic850.N29
open Finset Matrix
variable {p : ℕ} [Fact p.Prime]

theorem val_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,padicValNat.mul (hf i (mem_insert_self _ _))
        (prod_ne_zero_iff.mpr (fun j hj => hf j (mem_insert_of_mem hj))),
        ih (fun j hj => hf j (mem_insert_of_mem hj))]

def diffVal (p : ℕ) {ι : Type*} (a : ι → ℕ) (i j : ι) : ℕ :=
  padicValNat p ((a j:ℤ)-(a i:ℤ)).natAbs

theorem diffVal_symm {ι : Type*} (a : ι → ℕ) (i j : ι) :
    diffVal p a i j = diffVal p a j i := by
  unfold diffVal
  rw [←Int.natAbs_neg (↑(a j)-(↑(a i):ℤ)),neg_sub]

theorem vandVal {M : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a) :
    2*padicValNat p (Matrix.vandermonde fun i => (a i:ℤ)).det.natAbs =
      ∑ i : Fin M, ∑ j ∈ univ.erase i, diffVal p a i j := by
  classical
  rw [Matrix.det_vandermonde,natAbs_prod]
  simp_rw [natAbs_prod]
  have hn (i j : Fin M) (h : i < j) : ((a j:ℤ)-(a i:ℤ)).natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    exact sub_ne_zero.mpr (by exact_mod_cast ha.ne h.ne')
  rw [val_prod _ _ (fun i _ => prod_ne_zero_iff.mpr (fun j hj => hn i j (mem_Ioi.mp hj)))]
  simp_rw [val_prod _ _ (fun j hj => hn _ j (mem_Ioi.mp hj))]
  change 2*(∑ i : Fin M,∑ j ∈ Ioi i,diffVal p a i j) = _
  exact_mod_cast (Momentos26.triangularSum (fun i j => (diffVal p a i j:ℝ))
    (fun i j => by change (diffVal p a i j:ℝ) = (diffVal p a j i:ℝ); rw [diffVal_symm (p:=p) a i j])).symm

theorem factorialDvdVand {M : ℕ} (a : Fin M → ℕ) :
    (∏ i : Fin M,i.val.factorial) ∣ (Matrix.vandermonde fun i => (a i:ℤ)).det.natAbs := by
  have h := binomial_det_int a
  rw [←h,Int.natAbs_mul,natAbs_prod]
  simp only [Int.natAbs_natCast]
  exact dvd_mul_right _ _

theorem vandNonzero {M : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a) :
    (Matrix.vandermonde fun i => (a i:ℤ)).det.natAbs ≠ 0 := by
  apply Int.natAbs_ne_zero.mpr
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro i j h
  exact ha (by change (a i:ℤ) = (a j:ℤ) at h; exact_mod_cast h)

theorem val_factorialDvd {M : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a) :
    (∑ i : Fin M,padicValNat p i.val.factorial) ≤
      padicValNat p (Matrix.vandermonde fun i => (a i:ℤ)).det.natAbs := by
  rw [←val_prod _ _ (fun _ _ => Nat.factorial_ne_zero _)]
  exact (padicValNat_dvd_iff_le (vandNonzero a ha)).mp ((pow_padicValNat_dvd (p:=p)).trans (factorialDvdVand a))

/-- Exact contribution of the common residue from every distinct pair. -/
theorem diffVal_div {M : ℕ} (a : Fin M → ℕ) (ha : Function.Injective a)
    (i j : Fin M) (hij : i ≠ j) (hr : a i % p = a j % p) :
    diffVal p a i j = 1+diffVal p (fun k => a k/p) i j := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hd := Nat.mod_add_div (a i) p
  have he := Nat.mod_add_div (a j) p
  have hd' : ((a i % p:ℕ):ℤ) + (p:ℤ)*(a i/p:ℕ) = a i := by exact_mod_cast hd
  have he' : ((a j % p:ℕ):ℤ) + (p:ℤ)*(a j/p:ℕ) = a j := by exact_mod_cast he
  have h : (a j:ℤ)-(a i:ℤ) = (p:ℤ)*((a j/p:ℕ)-(a i/p:ℕ):ℤ) := by
    rw [hr] at hd'
    linarith
  have hn : ((a j/p:ℕ)-(a i/p:ℕ):ℤ).natAbs ≠ 0 := by
    intro hz
    have hh := Int.natAbs_eq_zero.mp hz
    rw [hh,mul_zero] at h
    exact ha.ne hij (by exact_mod_cast (sub_eq_zero.mp h).symm)
  unfold diffVal
  rw [h,Int.natAbs_mul,Int.natAbs_natCast,padicValNat.mul hp hn,padicValNat_self]
end Cubic850.N29
