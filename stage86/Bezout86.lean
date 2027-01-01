import Dim86
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace Stage86
open MvPolynomial Module
noncomputable section
set_option maxHeartbeats 1500000

variable {F : Type} [Field F] {f g : MvPolynomial (Fin 2) F}

private abbrev PolyB (F : Type) [Field F] (n : ℕ) := restrictTotalDegree (Fin 2) F n

/-- Two spaces of truncated multiples in total degree at most a+b+n. -/
private def combineB (f g : MvPolynomial (Fin 2) F) (n : ℕ) :
    (PolyB F (g.totalDegree+n) × PolyB F (f.totalDegree+n)) →ₗ[F]
      (PolyB F (f.totalDegree+g.totalDegree+n)) where
  toFun x := ⟨f*x.1.val - g*x.2.val, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    have hu := (mem_restrictTotalDegree _ _ _).mp x.1.property
    have hv := (mem_restrictTotalDegree _ _ _).mp x.2.property
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by omega)⟩
  map_add' x y := by
    apply Subtype.ext
    change f*(x.1.val+y.1.val)-g*(x.2.val+y.2.val) =
      (f*x.1.val-g*x.2.val)+(f*y.1.val-g*y.2.val)
    ring
  map_smul' c x := by
    apply Subtype.ext
    change f*(c • x.1.val)-g*(c • x.2.val) = c • (f*x.1.val-g*x.2.val)
    rw [mul_smul_comm, mul_smul_comm, smul_sub]

/-- Every common product gives a dependence. -/
private def syzygyB (f g : MvPolynomial (Fin 2) F) (n : ℕ) :
    (PolyB F n) →ₗ[F] (PolyB F (g.totalDegree+n) × PolyB F (f.totalDegree+n)) where
  toFun x := (⟨g*x.val, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left
      ((mem_restrictTotalDegree _ _ _).mp x.property) _)⟩,
    ⟨f*x.val, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left
      ((mem_restrictTotalDegree _ _ _).mp x.property) _)⟩)
  map_add' x y := by
    apply Prod.ext
    · exact Subtype.ext (mul_add g x.val y.val)
    · exact Subtype.ext (mul_add f x.val y.val)
  map_smul' c x := by
    apply Prod.ext
    · exact Subtype.ext (mul_smul_comm c g x.val)
    · exact Subtype.ext (mul_smul_comm c f x.val)

/-- Conversely a dependence f u = g v has v = f q and u = g q.
    Additivity of total degree bounds the degree of q. -/
private theorem kernelB (hf : Irreducible f) (hg : ¬ f ∣ g) (n : ℕ) :
    LinearMap.ker (combineB f g n) ≤ LinearMap.range (syzygyB f g n) := by
  rintro ⟨u,v⟩ hx
  have he : f*u.val = g*v.val := by
    apply sub_eq_zero.mp
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  have hd : f ∣ g*v.val := ⟨u.val,he.symm⟩
  obtain ⟨q,hq⟩ := (hf.prime.dvd_or_dvd hd).resolve_left hg
  have hdeg : q ∈ PolyB F n := by
    by_cases hz : q=0
    · rw [hz]; exact Submodule.zero_mem _
    apply (mem_restrictTotalDegree _ _ _).mpr
    have h := (mem_restrictTotalDegree _ _ _).mp v.property
    rw [hq,totalDegree_mul_of_isDomain hf.ne_zero hz] at h
    omega
  have hu : g*q = u.val := by
    apply mul_left_cancel₀ hf.ne_zero
    rw [he,hq,mul_left_comm]
  exact ⟨⟨q,hdeg⟩,Prod.ext (Subtype.ext hu) (Subtype.ext hq.symm)⟩

/-- A finite collection of distinct common zeros of an irreducible plane
    curve and a polynomial not divisible by it has size at most the product
    of degrees. The proof uses only linear algebra and factorization. -/
theorem bezout86 (hf : Irreducible f) (hg : ¬ f ∣ g) (S : Finset (Fin 2 → F))
    (hv : ∀ x ∈ S, MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  let n := S.card
  let D := f.totalDegree + g.totalDegree + n
  have he := (eval86 S D).finrank_range_add_finrank_ker
  have hsurj := evalSurj86 S (D:=D) (by unfold D n; omega)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe] at he
  have hs : LinearMap.range (combineB f g n) ≤ LinearMap.ker (eval86 S D) := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext x
    change eval x.val (f*u.val - g*v.val) = 0
    rw [map_sub,map_mul,map_mul,(hv x.val x.property).1,(hv x.val x.property).2]
    ring
  have hr := Submodule.finrank_mono hs
  have hc := (combineB f g n).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hc
  have hk := (Submodule.finrank_mono (kernelB hf hg n)).trans (syzygyB f g n).finrank_range_le
  have hd : S.card + finrank F (PolyB F (g.totalDegree+n)) +
      finrank F (PolyB F (f.totalDegree+n)) ≤ finrank F (PolyB F D) + finrank F (PolyB F n) := by
    linarith only [he,hr,hc,hk]
  have h := Nat.mul_le_mul_left 2 hd
  simp only [Nat.mul_add,PolyB,twoDim86] at h
  unfold D at h
  nlinarith only [h]

end
end Stage86
#print axioms Stage86.bezout86
