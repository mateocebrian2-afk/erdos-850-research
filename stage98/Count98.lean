import Fibre98
import Mathlib.Data.Fintype.Pi

/-! Count supported integers by splitting all their exponents at once.
The modulus r of the exponents is free. -/
namespace Stage98
open Stage97
set_option maxHeartbeats 1500000

def rootPart98 (b A r : ℕ) := ∏ p ∈ b.primeFactors, p^(A.factorization p / r)
def tail98 (b A r : ℕ) := ∏ p ∈ b.primeFactors, p^(A.factorization p % r)

theorem split98 {b A : ℕ} (hb : 0<b) (ha : supported98 b A) (r : ℕ) :
    A=rootPart98 b A r ^ r * tail98 b A r := by
  have he : (∏ p ∈ A.primeFactors, p ^ A.factorization p) = A :=
    Nat.factorization_prod_pow_eq_self ha.1.ne'
  have hs : A.primeFactors ⊆ b.primeFactors := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨h,ha.2 p h (Nat.dvd_of_mem_primeFactors hp),hb.ne'⟩
  have hh : (∏ p ∈ b.primeFactors, p ^ A.factorization p) = A := by
    rw [←Finset.prod_subset hs _]
    · exact he
    intro p _ hn
    have hz : A.factorization p=0 := by
      by_contra h
      exact hn (show p∈A.factorization.support from Finsupp.mem_support_iff.mpr h)
    rw [hz,pow_zero]
  unfold rootPart98 tail98
  rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply hh.symm.trans
  apply Finset.prod_congr rfl
  intro p _
  rw [←pow_mul,←pow_add,mul_comm (A.factorization p / r),Nat.div_add_mod]

theorem supportedCount98 {b U r : ℕ} {S : Finset ℕ}
    (hb : 0<b) (hr : 0<r) (ha : ∀ A∈S, supported98 b A ∧ A<U^r) :
    S.card ≤ U*r^b.primeFactors.card := by
  classical
  let f : ℕ → (↥b.primeFactors → Fin r) :=
    fun A p => ⟨A.factorization p.val % r,Nat.mod_lt _ hr⟩
  let code := fun A => (rootPart98 b A r, f A)
  let T := Finset.range U ×ˢ (Finset.univ : Finset (↥b.primeFactors → Fin r))
  have hm : Set.MapsTo code (↑S : Set ℕ) (↑T : Set (ℕ × (↥b.primeFactors → Fin r))) := by
    intro A h
    obtain ⟨hs,hu⟩ := ha A h
    have he := split98 hb hs r
    have ht : 0<tail98 b A r := Nat.pos_of_mul_pos_left (he ▸ hs.1)
    have hl := lt_of_le_of_lt (Nat.le_mul_of_pos_right (rootPart98 b A r^r) ht)
      (he.symm.trans_lt hu)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      ((Nat.pow_lt_pow_iff_left hr.ne').mp hl),Finset.mem_univ _⟩
  have hi : Set.InjOn code (↑S : Set ℕ) := by
    intro A h B k he
    have hx : rootPart98 b A r=rootPart98 b B r := congrArg Prod.fst he
    have hf : f A=f B := congrArg Prod.snd he
    have ht : tail98 b A r=tail98 b B r := by
      unfold tail98
      apply Finset.prod_congr rfl
      intro p hp
      have hh : A.factorization p % r = B.factorization p % r :=
        congrArg Fin.val (congrFun hf ⟨p,hp⟩)
      rw [hh]
    exact (split98 hb (ha A h).1 r).trans (by rw [hx,ht,←split98 hb (ha B k).1 r])
  have hc := Finset.card_le_card_of_injOn code hm hi
  simpa only [T,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe] using hc

end Stage98
