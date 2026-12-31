import Val39
namespace Quintic850.N39
open Finset Nat
set_option maxHeartbeats 800000

/-- Remainder subtraction, expressed only with nonnegative integers. -/
theorem subResidue {p n k : ℕ} (hp : 0<p) (hk : k≤n) :
    (n-k)%p = if k%p≤n%p then n%p-k%p else p+n%p-k%p := by
  have E := Nat.add_mod_add_ite (a:=k) (b:=n-k) (c:=p)
  rw [show k+(n-k)=n by omega] at E
  have H := Nat.mod_lt k hp
  have H' := Nat.mod_lt (n-k) hp
  have H'' := Nat.mod_lt n hp
  split_ifs at E ⊢ <;> omega

/-- First-level Kummer carry as a function of the coefficient's remainder. -/
def carry (p r l : ℕ) : ℕ :=
  if p≤r+(if l≤r then r-l else p+r-l) then 1 else 0

def plusIndex (p r z : ℕ) : ℕ := (r+z)%p
def minusIndex (p r z : ℕ) : ℕ := (r+p-z)%p

/-- Both signs wrap precisely when the remainder is in the favourable interval. -/
theorem indicesSmall {p r z : ℕ} (hp : 0<p) (hr : r<p) (hz : 0<z) (hzp : z<p) :
    (plusIndex p r z < r ∧ minusIndex p r z < r) ↔
      z≤r ∧ p-z≤r := by
  unfold plusIndex minusIndex
  have E₁ : (r+z)%p = if r+z<p then r+z else r+z-p := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : p≤r+z),Nat.mod_eq_of_lt (by omega : r+z-p<p)]
  have E₂ : (r+p-z)%p = if z≤r then r-z else r+p-z := by
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod (by omega : p≤r+p-z)]
      rw [show r+p-z-p=r-z by omega,Nat.mod_eq_of_lt (by omega : r-z<p)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [E₁,E₂]
  split_ifs <;> omega

theorem indicesBound {p r z : ℕ} (hp : 0<p) (hr : r<p)
    (hz : 0<z) (hzp : z<p) (H : z≤r ∧ p-z≤r) :
    plusIndex p r z ≤2*r-p ∧ minusIndex p r z ≤2*r-p := by
  unfold plusIndex minusIndex
  rw [Nat.mod_eq_sub_mod (by omega : p≤r+z),Nat.mod_eq_of_lt (by omega : r+z-p<p)]
  rw [Nat.mod_eq_sub_mod (by omega : p≤r+p-z),Nat.mod_eq_of_lt (by omega : r+p-z-p<p)]
  omega

/-- Local criterion: for every coefficient index remainder, the valuation
    contribution from the carry and from either progression is at least one.
    Conversely just the coefficient remainder l=r witnesses failure. -/
theorem localCriterion {p r z : ℕ} (hp : 0<p) (hr : r<p)
    (hz : 0<z) (hzp : z<p) :
    (∀ l<p, 1≤carry p r l+(if plusIndex p r z<l then 1 else 0) ∧
             1≤carry p r l+(if minusIndex p r z<l then 1 else 0)) ↔
      z≤r ∧ p-z≤r := by
  constructor
  · intro H
    have H' := H r hr
    have C : carry p r r=0 := by simp [carry,not_le.mpr hr]
    rw [C,zero_add,zero_add] at H'
    have h₁ : plusIndex p r z<r := by by_contra h; simp [h] at H'
    have h₂ : minusIndex p r z<r := by by_contra h; simp [h] at H'
    exact (indicesSmall hp hr hz hzp).mp ⟨h₁,h₂⟩
  · intro H l hl
    have I := indicesBound hp hr hz hzp H
    have Hhalf : p≤2*r := by omega
    unfold carry
    split_ifs <;> omega

/-- The inverse of 5 modulo p, written by residue class. -/
def rho5 (p : ℕ) : ℕ :=
  if p%5=1 then (4*p+1)/5 else if p%5=2 then (2*p+1)/5
  else if p%5=3 then (3*p+1)/5 else (p+1)/5

theorem rho5Spec {p : ℕ} (hp : p.Prime) (hp7 : 7≤p) :
    0<rho5 p ∧ rho5 p<p ∧ (5*rho5 p ≡ 1 [MOD p]) := by
  have hn : ¬5∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have hh : p%5≠0 := by intro h; exact hn (Nat.dvd_of_mod_eq_zero h)
  have he : p%5<5 := Nat.mod_lt _ (by decide)
  unfold rho5
  split_ifs with h1 h2 h3
  · refine ⟨by omega,by omega,?_⟩
    rw [show 5*((4*p+1)/5)=4*p+1 by omega,Nat.ModEq,Nat.add_mod,
      Nat.mul_mod_left,zero_add,Nat.mod_mod]
  · refine ⟨by omega,by omega,?_⟩
    rw [show 5*((2*p+1)/5)=2*p+1 by omega,Nat.ModEq,Nat.add_mod,
      Nat.mul_mod_left,zero_add,Nat.mod_mod]
  · refine ⟨by omega,by omega,?_⟩
    rw [show 5*((3*p+1)/5)=3*p+1 by omega,Nat.ModEq,Nat.add_mod,
      Nat.mul_mod_left,zero_add,Nat.mod_mod]
  · refine ⟨by omega,by omega,?_⟩
    rw [show 5*((p+1)/5)=p+1 by omega,Nat.ModEq,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod]

/-- Exact endpoints including the one-unit corrections. -/
theorem residueIntervals {p r : ℕ} (hp : p.Prime) (hp7 : 7≤p)
    (hr : r<p) :
    (rho5 p≤r ∧ p-rho5 p≤r) ↔
      ((p%5=1 ∧ 4*p+1≤5*r) ∨ (p%5=2 ∧ 3*p-1≤5*r) ∨
       (p%5=3 ∧ 3*p+1≤5*r) ∨ (p%5=4 ∧ 4*p-1≤5*r)) := by
  have hn : ¬5∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have hh : p%5≠0 := by intro h; exact hn (Nat.dvd_of_mod_eq_zero h)
  have he : p%5<5 := Nat.mod_lt _ (by decide)
  unfold rho5
  split_ifs <;> omega

end Quintic850.N39
#print axioms Quintic850.N39.localCriterion
#print axioms Quintic850.N39.rho5Spec
#print axioms Quintic850.N39.residueIntervals
