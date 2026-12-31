import Nested36
namespace Cubic850.N29
open Finset Matrix
variable {N W R V : ℕ} {S : Fin W → ℕ}
set_option linter.unusedSectionVars false

noncomputable def nestedReward (p : ℕ) (e : Ix (N:=N) (S:=S))
    (σ : Equiv.Perm (Fin N)) (r : Fin N → Fin R) (s : Fin N → Fin V) : ℕ :=
  ∑ k : Fin W,∑ v : Fin R,
    (fiberSize (fun f : Fin (S k) => r (Momentos26.col e σ k f)) v *
      (fiberSize (fun f : Fin (S k) => r (Momentos26.col e σ k f)) v-1) +
      ∑ w : Fin V,reward p (fineSize (fun f : Fin (S k) => r (Momentos26.col e σ k f))
        (fun f : Fin (S k) => s (Momentos26.col e σ k f)) v w))

theorem maskNested {p : ℕ} [Fact p.Prime] (e : Ix (N:=N) (S:=S)) (t u : ℕ)
    (l m : Fin N → ℕ) (r : Fin N → Fin R) (s : Fin N → Fin V)
    (hr : ∀ i j,r i = r j → (t*l i+u*m i)%p = (t*l j+u*m j)%p)
    (hs : ∀ i j,r i = r j → s i = s j → (t*l i+u*m i)%p^2 = (t*l j+u*m j)%p^2)
    (g : Fin N → Fin W)
    (hd : (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin N), (∀ j, (e (σ j)).1 = g j) ∧
      nestedReward p e σ r s ≤ 2*padicValNat p
        (N27.fac e * (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det).natAbs := by
  classical
  obtain ⟨σ,hσ,h⟩ := maskVand e t u l m g hd
  refine ⟨σ,hσ,?_⟩
  let a (k : Fin W) (f : Fin (S k)) := t*l (Momentos26.col e σ k f)+u*m (Momentos26.col e σ k f)
  let Z (k : Fin W) := (Matrix.vandermonde fun f => (a k f:ℤ)).det.natAbs
  have hf : N27.fac e ≠ 0 := by
    unfold N27.fac
    exact prod_ne_zero_iff.mpr (fun _ _ => by exact_mod_cast Nat.factorial_ne_zero _)
  have hn : (∏ k,Z k) ≠ 0 := by rw [←h];exact Int.natAbs_ne_zero.mpr (mul_ne_zero hf hd)
  have hV (k : Fin W) : Z k ≠ 0 := prod_ne_zero_iff.mp hn k (mem_univ k)
  have ha (k : Fin W) : Function.Injective (a k) := by
    have hh := Matrix.det_vandermonde_ne_zero_iff.mp (Int.natAbs_ne_zero.mp (hV k))
    intro i j hij
    apply hh
    change (a k i:ℤ) = (a k j:ℤ)
    exact_mod_cast hij
  have hpart (k : Fin W) :=
    nestedVal (p:=p) (a k) (ha k)
      (fun f : Fin (S k) => r (Momentos26.col e σ k f))
      (fun f : Fin (S k) => s (Momentos26.col e σ k f)) (fun i j h => hr _ _ h) (fun i j h h' => hs _ _ h h')
  rw [h,val_prod _ _ (fun k _ => hV k),mul_sum]
  exact sum_le_sum (fun k (_ : k ∈ univ) => hpart k)

theorem normalizedNested (B : ℤ) (t u : ℕ) (e : Ix (N:=N) (S:=S))
    (l m : Fin N → ℕ) (a b : ℕ)
    (ha : ∀ σ : Equiv.Perm (Fin N), a ≤ N27.L l (fun j => (e (σ j)).1))
    (hb : ∀ σ : Equiv.Perm (Fin N), b ≤ N27.P m (fun j => (e (σ j)).1))
    (hB : B ≠ 0) : ∃ D : ℤ, (N27.mat B t u e l m).det = B^a*(-3:ℤ)^b*D ∧
      ∀ (p : ℕ) (_ : Fact p.Prime) (R V : ℕ) (r : Fin N → Fin R) (s : Fin N → Fin V) (E : ℕ),
      (∀ i j,r i = r j → (t*l i+u*m i)%p = (t*l j+u*m j)%p) →
      (∀ i j,r i = r j → s i = s j → (t*l i+u*m i)%p^2 = (t*l j+u*m j)%p^2) →
      (∀ σ : Equiv.Perm (Fin N), 2*E ≤ nestedReward p e σ r s +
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
  · intro p hp R V r s E hr hs hE
    letI : Fact p.Prime := hp
    rw [mul_sum]
    apply dvd_sum
    intro g _
    by_cases hz : (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det = 0
    · simp [F,hz]
    obtain ⟨σ,hσ,hh⟩ := maskNested e t u l m r s hr hs g hz
    have he := hE σ
    simp only [hσ] at he
    let Z := B^(N27.L l g-a)*(-3:ℤ)^(N27.P m g-b)
    let M := (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det
    have hZ : Z ≠ 0 := mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ (by norm_num))
    have hfac : N27.fac e ≠ 0 := by
      unfold N27.fac
      exact prod_ne_zero_iff.mpr (fun _ _ => by exact_mod_cast Nat.factorial_ne_zero _)
    have hM : (N27.fac e*M).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hfac hz)
    change 2*E ≤ nestedReward p e σ r s + 2*padicValNat p Z.natAbs at he
    change (p:ℤ)^E ∣ N27.fac e*(Z*M)
    have hEq : N27.fac e*(Z*M) = Z*(N27.fac e*M) := by ring
    rw [hEq,←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul]
    apply (padicValNat_dvd_iff_le (mul_ne_zero (Int.natAbs_ne_zero.mpr hZ) hM)).mpr
    rw [padicValNat.mul (Int.natAbs_ne_zero.mpr hZ) hM]
    change nestedReward p e σ r s ≤ 2*padicValNat p (N27.fac e*M).natAbs at hh
    omega

end Cubic850.N29
#print axioms Cubic850.N29.maskNested
#print axioms Cubic850.N29.normalizedNested
