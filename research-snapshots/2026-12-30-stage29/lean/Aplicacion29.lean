import Tabla29
namespace Cubic850.N29
open Finset
variable {N W R : ℕ} {S : Fin W → ℕ}
set_option linter.unusedSectionVars false

/-- Uniform Cauchy bound for any number of residue classes. -/
theorem countSquare (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (hR : 0 < R) :
    (∑ k,(S k:ℝ)^2)/(R:ℝ) ≤ ∑ k,∑ v : Fin R,(count e σ r k v:ℝ)^2 := by
  classical
  rw [sum_div]
  apply sum_le_sum
  intro k _
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin R))
    (fun v => (count e σ r k v:ℝ)) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  have he : (∑ v : Fin R,(count e σ r k v:ℝ)) = S k := by exact_mod_cast rowCount e σ r k
  rw [he] at hc
  exact (div_le_iff₀ (by exact_mod_cast hR : 0 < (R:ℝ))).mpr (by simpa [mul_comm] using hc)

theorem rewardUniform {p : ℕ} (hp : p.Prime) (d : ℕ)
    (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (hR : 0 < R) :
    (1+geom p d)*((∑ k,(S k:ℝ)^2)/(R:ℝ))-
      (1+geom p d+2*d)*N ≤ residueReward p e σ r := by
  have h := rewardTable hp d e σ r
  have hpos : 0 ≤ 1+geom p d := by unfold geom;positivity
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (countSquare e σ r hR) hpos) _).trans h

/-- Capacity of any class supported by a unique column l. -/
theorem singleColumn {J : ℕ} (l m : Fin N → ℕ) (r : Fin N → Fin R) (v : Fin R)
    (hm : ∀ j,m j < J) (hi : Function.Injective (fun j => (l j,m j)))
    (hs : ∀ i j,r i = v → r j = v → l i = l j) :
    fiberSize r v ≤ J := by
  classical
  let f : {j // r j = v} → Fin J := fun j => ⟨m j.val,hm j.val⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply hi
    exact Prod.ext (hs i.val j.val i.property j.property) (congrArg Fin.val h)
  simpa [fiberSize] using Fintype.card_le_of_injective f hf

def residue3 (l : Fin N → ℕ) : Fin N → Fin 3 := fun j => ⟨l j%3,Nat.mod_lt _ (by decide)⟩

/-- Four columns 0,1,2,3 force at least N-2J points into class 0. -/
theorem capacityThree {J : ℕ} (l m : Fin N → ℕ)
    (hl : ∀ j,l j < 4) (hm : ∀ j,m j < J)
    (hi : Function.Injective (fun j => (l j,m j))) :
    N ≤ fiberSize (residue3 l) 0 + 2*J := by
  have hs (v : Fin 3) (hv : v ≠ 0) : fiberSize (residue3 l) v ≤ J := by
    refine singleColumn l m _ v hm hi ?_
    intro i j h h'
    have h1 := congrArg Fin.val h
    have h2 := congrArg Fin.val h'
    have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
    change l i % 3 = v.val at h1
    change l j % 3 = v.val at h2
    have := hl i
    have := hl j
    omega
  have h := fiberTotal (residue3 l)
  simp [Fin.sum_univ_succ] at h
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  omega

/-- Transfer a real-valued reward certificate to the normalized integer;
at most one unit of valuation is lost to rounding. All primes share D. -/
theorem normalizedReal (B : ℤ) (t u : ℕ) (e : Ix (N:=N) (S:=S))
    (l m : Fin N → ℕ) (a b : ℕ)
    (ha : ∀ σ : Equiv.Perm (Fin N),a ≤ N27.L l (fun j => (e (σ j)).1))
    (hb : ∀ σ : Equiv.Perm (Fin N),b ≤ N27.P m (fun j => (e (σ j)).1))
    (hB : B ≠ 0) (hd : (N27.mat B t u e l m).det ≠ 0) :
    ∃ D : ℤ, (N27.mat B t u e l m).det = B^a*(-3:ℤ)^b*D ∧ D ≠ 0 ∧
      ∀ (p : ℕ) (hp : p.Prime) (R : ℕ) (r : Fin N → Fin R) (C : ℝ),
      (∀ i j,r i = r j → (t*l i+u*m i)%p = (t*l j+u*m j)%p) →
      (∀ σ : Equiv.Perm (Fin N), C ≤ (residueReward p e σ r:ℝ) +
        2*padicValNat p (B^(N27.L l (fun j => (e (σ j)).1)-a)*
          (-3:ℤ)^(N27.P m (fun j => (e (σ j)).1)-b)).natAbs) →
      C < 2*(padicValNat p (N27.fac e*D).natAbs:ℝ)+2 := by
  obtain ⟨D,hD,h⟩ := normalizedResidue B t u e l m a b ha hb hB
  have hD0 : D ≠ 0 := by intro hh;apply hd;rw [hD,hh,mul_zero]
  refine ⟨D,hD,hD0,?_⟩
  intro p hp R r C hr hc
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! hbad
  let E := padicValNat p (N27.fac e*D).natAbs + 1
  have hh : (p:ℤ)^E ∣ N27.fac e*D := by
    apply h p ⟨hp⟩ R r E hr
    intro σ
    have he := hc σ
    have he' : 2*(E:ℝ) ≤ (residueReward p e σ r:ℝ) +
        2*padicValNat p (B^(N27.L l (fun j => (e (σ j)).1)-a)*
          (-3:ℤ)^(N27.P m (fun j => (e (σ j)).1)-b)).natAbs := by
      dsimp [E]
      push_cast
      linarith only [he,hbad]
    exact_mod_cast he' 
  have hf : N27.fac e ≠ 0 := by
    classical
    unfold N27.fac
    exact prod_ne_zero_iff.mpr (fun _ _ => by exact_mod_cast Nat.factorial_ne_zero _)
  have hn := Int.natAbs_ne_zero.mpr (mul_ne_zero hf hD0)
  have ht := Int.natAbs_dvd_natAbs.mpr hh
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at ht
  have hcontr := (padicValNat_dvd_iff_le hn).mp ht
  dsimp [E] at hcontr
  omega

end Cubic850.N29
#print axioms Cubic850.N29.capacityThree
#print axioms Cubic850.N29.normalizedReal
