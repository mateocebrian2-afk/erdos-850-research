import Bessel40
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
namespace Erdos850.N40
open Finset Nat Polynomial
noncomputable section
set_option maxHeartbeats 1500000

theorem castNonzeroPrime {p k : ℕ} (hk : 0<k) (hp : k<p) :
    (k:ZMod p)≠0 := by
  intro H
  have hd := (ZMod.natCast_eq_zero_iff k p).mp H
  exact (not_le_of_gt hp) (Nat.le_of_dvd hk hd)

theorem besselCoeffVanish {p n j : ℕ} (hp : p.Prime) (hj : p≤j) :
    (besselCoeff n j:ZMod p)=0 := by
  have H := dvd_trans (Nat.dvd_factorial hp.pos hj) (Nat.factorial_dvd_descFactorial n j)
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left H _)

/-- Over F_p the entire polynomial depends only on n(n+1) mod p. -/
theorem besselReduction {p n h : ℕ} [Fact p.Prime]
    (H : (n:ZMod p)*((n:ZMod p)+1)=(h:ZMod p)*((h:ZMod p)+1)) (s : ZMod p) :
    bessel n s=bessel h s := by
  have hp := Fact.out (p:=p.Prime)
  have hc : ∀ j : ℕ, (besselCoeff n j:ZMod p)=(besselCoeff h j:ZMod p) := by
    intro j
    induction j with
    | zero => simp [besselCoeff]
    | succ j ih =>
      by_cases hj : p≤j+1
      · rw [besselCoeffVanish hp hj,besselCoeffVanish hp hj]
      · have hk : ((j:ZMod p)+1)≠0 := by
          simpa using castNonzeroPrime (p:=p) (k:=j+1) (by omega) (by omega)
        apply mul_left_cancel₀ hk
        rw [besselRecCast,besselRecCast,H,ih]
  ext j
  rw [besselPolyCoeff,besselPolyCoeff,hc]

/-- Reflection n ↦ −n−1 reduces the degree below p/2. -/
theorem besselSmallRepresentative (p n : ℕ) [Fact p.Prime] :
    ∃ h : ℕ, 2*h<p ∧ ∀ s : ZMod p, bessel n s=bessel h s := by
  have hp := Fact.out (p:=p.Prime)
  let r := n%p
  have hr : r<p := Nat.mod_lt n hp.pos
  have hN : (n:ZMod p)=(r:ZMod p) := (ZMod.natCast_mod n p).symm
  by_cases H : 2*r<p
  · exact ⟨r,H,fun s => besselReduction (by rw [hN]) s⟩
  · let h := p-1-r
    refine ⟨h,by unfold h;omega,?_⟩
    intro s
    apply besselReduction
    rw [hN]
    have E : (h:ZMod p)=-(r:ZMod p)-1 := by
      unfold h
      rw [Nat.cast_sub (by omega : r≤p-1),Nat.cast_sub hp.one_lt.le]
      have hP : (p:ZMod p)=0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl _)
      rw [hP]
      push_cast
      ring
    rw [E]
    ring

theorem besselPrimeNoCommon (p n : ℕ) [Fact p.Prime] (x : ZMod p) :
    ¬ ((bessel n (1:ZMod p)).eval x=0 ∧ (bessel n (-1:ZMod p)).eval x=0) := by
  obtain ⟨h,hh,H⟩ := besselSmallRepresentative p n
  rw [H 1,H (-1)]
  exact besselNoCommonRoot h (fun k hk hk' => castNonzeroPrime hk (hk'.trans_lt hh)) x

end
end Erdos850.N40
#print axioms Erdos850.N40.besselReduction
#print axioms Erdos850.N40.besselPrimeNoCommon
