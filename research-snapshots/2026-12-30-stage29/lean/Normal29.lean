import Residuo29
namespace Cubic850.N29
open Finset Matrix
variable {N W R : ℕ} {S : Fin W → ℕ}
set_option linter.unusedSectionVars false

def reward (p n : ℕ) : ℕ :=
  n*(n-1)+2*(∑ i : Fin n,padicValNat p i.val.factorial)

noncomputable def residueReward (p : ℕ) (e : Ix (N:=N) (S:=S))
    (σ : Equiv.Perm (Fin N)) (r : Fin N → Fin R) : ℕ :=
  ∑ k : Fin W,∑ v : Fin R,reward p (fiberSize (fun f : Fin (S k) => r (Momentos26.col e σ k f)) v)

/-- Exact prime gain for a nonzero mask; groups are the actual fibers
of the assignment of columns. -/
theorem maskVal {p : ℕ} [Fact p.Prime] (e : Ix (N:=N) (S:=S)) (t u : ℕ)
    (l m : Fin N → ℕ) (r : Fin N → Fin R)
    (hr : ∀ i j,r i = r j → (t*l i+u*m i)%p = (t*l j+u*m j)%p)
    (g : Fin N → Fin W)
    (hd : (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin N), (∀ j, (e (σ j)).1 = g j) ∧
      residueReward p e σ r ≤ 2*padicValNat p
        (N27.fac e * (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det).natAbs := by
  classical
  obtain ⟨σ,hσ,h⟩ := maskVand e t u l m g hd
  refine ⟨σ,hσ,?_⟩
  let a (k : Fin W) (f : Fin (S k)) := t*l (Momentos26.col e σ k f)+u*m (Momentos26.col e σ k f)
  let V (k : Fin W) := (Matrix.vandermonde fun f => (a k f:ℤ)).det.natAbs
  have hf : N27.fac e ≠ 0 := by
    unfold N27.fac
    exact prod_ne_zero_iff.mpr (fun _ _ => by exact_mod_cast Nat.factorial_ne_zero _)
  have hn : (∏ k,V k) ≠ 0 := by rw [←h];exact Int.natAbs_ne_zero.mpr (mul_ne_zero hf hd)
  have hV (k : Fin W) : V k ≠ 0 := prod_ne_zero_iff.mp hn k (mem_univ k)
  have ha (k : Fin W) : Function.Injective (a k) := by
    have hh := Matrix.det_vandermonde_ne_zero_iff.mp (Int.natAbs_ne_zero.mp (hV k))
    intro i j hij
    apply hh
    change (a k i:ℤ) = (a k j:ℤ)
    exact_mod_cast hij
  have hpart (k : Fin W) :=
    partitionVal (p:=p) (a k) (ha k)
      (fun f : Fin (S k) => r (Momentos26.col e σ k f)) (fun i j h => hr _ _ h)
  rw [h,val_prod _ _ (fun k _ => hV k),mul_sum]
  exact sum_le_sum (fun k (_ : k ∈ univ) => hpart k)

/-- When a prime divides u, columns with the same l modulo that prime
are congruent, independently of t and m. -/
theorem columnResidue {p t u : ℕ} (hu : p ∣ u) (l m : Fin N → ℕ)
    (r : Fin N → Fin R)
    (hr : ∀ i j,r i = r j → l i % p = l j % p) :
    ∀ i j,r i = r j → (t*l i+u*m i)%p = (t*l j+u*m j)%p := by
  intro i j h
  have hz (v : Fin N) : (u*m v)%p = 0 := by
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hu _)
  -- Each product involving u vanishes modulo p.
  have he (v : Fin N) : (t*l v+u*m v)%p = (t*l v)%p := by
    rw [Nat.add_mod,hz v,Nat.add_zero,Nat.mod_mod]
  rw [he i,he j,Nat.mul_mod t (l i),Nat.mul_mod t (l j),hr i j h]

/-- Normalization preserves all certified prime gains, INCLUDING the extra
prime factors of each remaining monomial. This can be used for 3 and 5
simultaneously with independent certificates. -/
theorem normalizedResidue (B : ℤ) (t u : ℕ) (e : Ix (N:=N) (S:=S))
    (l m : Fin N → ℕ) (a b : ℕ)
    (ha : ∀ σ : Equiv.Perm (Fin N), a ≤ N27.L l (fun j => (e (σ j)).1))
    (hb : ∀ σ : Equiv.Perm (Fin N), b ≤ N27.P m (fun j => (e (σ j)).1))
    (hB : B ≠ 0) : ∃ D : ℤ, (N27.mat B t u e l m).det = B^a*(-3:ℤ)^b*D ∧
      ∀ (p : ℕ) (_ : Fact p.Prime) (R : ℕ) (r : Fin N → Fin R) (E : ℕ),
      (∀ i j,r i = r j → (t*l i+u*m i)%p = (t*l j+u*m j)%p) →
      (∀ σ : Equiv.Perm (Fin N), 2*E ≤ residueReward p e σ r +
        2*padicValNat p (B^(N27.L l (fun j => (e (σ j)).1)-a)*
          (-3:ℤ)^(N27.P m (fun j => (e (σ j)).1)-b)).natAbs) →
      (p:ℤ)^E ∣ N27.fac e*D := by
  classical
  let F : (Fin N → Fin W) → ℤ := fun g =>
    B^(N27.L l g-a)*(-3:ℤ)^(N27.P m g-b)*(N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det
  refine ⟨∑ g,F g,?_,?_⟩
  · rw [N27.laplaceInt _ (fun i => (e i).1),mul_sum]
    apply sum_congr rfl
    intro g _
    rw [N27.maskDet]
    by_cases hz : (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det = 0
    · simp [F,hz]
    obtain ⟨σ,hσ⟩ := N27.permOfNonzeroInt _ _ _ hz
    have ha' : a ≤ N27.L l g := by simpa only [hσ] using ha σ
    have hb' : b ≤ N27.P m g := by simpa only [hσ] using hb σ
    unfold F
    rw [show N27.L l g = a+(N27.L l g-a) by omega,
      show N27.P m g = b+(N27.P m g-b) by omega]
    simp only [Nat.add_sub_cancel_left,pow_add]
    ring
  · intro p hp R r E hr hE
    letI : Fact p.Prime := hp
    rw [mul_sum]
    apply dvd_sum
    intro g _
    by_cases hz : (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det = 0
    · simp [F,hz]
    obtain ⟨σ,hσ,hh⟩ := maskVal e t u l m r hr g hz
    have he := hE σ
    simp only [hσ] at he
    let Z := B^(N27.L l g-a)*(-3:ℤ)^(N27.P m g-b)
    let M := (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det
    have hZ : Z ≠ 0 := mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ (by norm_num))
    have hfac : N27.fac e ≠ 0 := by
      unfold N27.fac
      exact prod_ne_zero_iff.mpr (fun _ _ => by exact_mod_cast Nat.factorial_ne_zero _)
    have hM : (N27.fac e*M).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hfac hz)
    change 2*E ≤ residueReward p e σ r + 2*padicValNat p Z.natAbs at he
    change (p:ℤ)^E ∣ N27.fac e*(Z*M)
    have hEq : N27.fac e*(Z*M) = Z*(N27.fac e*M) := by ring
    rw [hEq,←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul]
    apply (padicValNat_dvd_iff_le (mul_ne_zero (Int.natAbs_ne_zero.mpr hZ) hM)).mpr
    rw [padicValNat.mul (Int.natAbs_ne_zero.mpr hZ) hM]
    change residueReward p e σ r ≤ 2*padicValNat p (N27.fac e*M).natAbs at hh
    omega

end Cubic850.N29
#print axioms Cubic850.N29.maskVal
#print axioms Cubic850.N29.normalizedResidue
