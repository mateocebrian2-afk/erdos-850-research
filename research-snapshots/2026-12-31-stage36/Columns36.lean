import Normal36
namespace Cubic850.N29
open Finset Matrix
variable {N W : ℕ} {S : Fin W → ℕ}

def colMod (m : ℕ) (hm : 0 < m) (l : Fin N → ℕ) : Fin N → Fin m :=
  fun i => ⟨l i % m,Nat.mod_lt _ hm⟩

/-- At u=9, every row's actual assignment contributes its two nested
populations, as well as the ternary valuation of the normalized monomial. -/
theorem normalized9 (B : ℤ) (t : ℕ) (e : Ix (N:=N) (S:=S))
    (l m : Fin N → ℕ) (a b : ℕ)
    (ha : ∀ σ : Equiv.Perm (Fin N), a ≤ N27.L l (fun j => (e (σ j)).1))
    (hb : ∀ σ : Equiv.Perm (Fin N), b ≤ N27.P m (fun j => (e (σ j)).1))
    (hB : B ≠ 0) : ∃ D : ℤ, (N27.mat B t 9 e l m).det = B^a*(-3:ℤ)^b*D ∧
      ∀ E : ℕ,
      (∀ σ : Equiv.Perm (Fin N), 2*E ≤
        nestedReward 3 e σ (colMod 3 (by decide) l) (colMod 9 (by decide) l) +
        2*padicValNat 3 (B^(N27.L l (fun j => (e (σ j)).1)-a)*
          (-3:ℤ)^(N27.P m (fun j => (e (σ j)).1)-b)).natAbs) →
      (3:ℤ)^E ∣ N27.fac e*D := by
  obtain ⟨D,hD,h⟩ := normalizedNested B t 9 e l m a b ha hb hB
  refine ⟨D,hD,?_⟩
  intro E hE
  let r := colMod 3 (by decide) l
  let s := colMod 9 (by decide) l
  have hr (i j : Fin N) (hij : r i = r j) : l i % 3 = l j % 3 := congrArg Fin.val hij
  have hs (i j : Fin N) (hij : s i = s j) : l i % 9 = l j % 9 := congrArg Fin.val hij
  apply h 3 ⟨by decide⟩ 3 9 r s E
  · exact columnResidue (by decide : 3 ∣ 9) l m r hr
  · intro i j _ hij
    exact columnResidue (by decide : 9 ∣ 9) l m s hs i j hij
  · exact hE

end Cubic850.N29
#print axioms Cubic850.N29.normalized9
