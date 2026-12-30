import Cota30
import Dual27
namespace Cubic850.N30
open Finset N29 Momentos26
variable {N W R : ℕ} {S : Fin W → ℕ}
set_option maxHeartbeats 1500000

/-- Linearize arbitrary residue populations by a separately chosen
dual coefficient for every pair (row, residue). -/
theorem weightedCount (e : N27.Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (lam : Fin W → Fin R → ℝ) :
    (∑ k,∑ v,lam k v*(count e σ r k v:ℝ)) =
      ∑ j,lam (e (σ j)).1 (r j) := by
  classical
  have he (k : Fin W) : (∑ v,lam k v*(count e σ r k v:ℝ)) =
      ∑ f : Fin (S k),lam k (r (Momentos26.col e σ k f)) := by
    unfold count
    simp_rw [fiberCount,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [he]
  let g (j : Fin N) := lam (e (σ j)).1 (r j)
  calc
    _ = ∑ i : (k : Fin W) × Fin (S k),g ((σ.trans e).symm i) := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro f _
      simp [g,Momentos26.col]
    _ = _ := ((σ.trans e).symm.sum_comp g)

/-- A dual lower estimate that couples the quadratic residue cost to any
linear monomial exponent. The same row assignment is used throughout. -/
theorem residueMonomialDual (e : N27.Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (y U : Fin N → ℝ) (h s : Fin W → ℝ)
    (lam : Fin W → Fin R → ℝ) (A : ℝ) (hA : 0 < A)
    (hU : ∀ k j,U j ≤ h k*y j+s k+lam k (r j)) :
    (∑ j,U j)-(∑ k,(S k:ℝ)*s k)-
      (∑ k,∑ v,(lam k v)^2/(4*A)) ≤
      (∑ j,h (e (σ j)).1*y j)+A*(∑ k,∑ v,(count e σ r k v:ℝ)^2) := by
  have hsq := sum_le_sum (s:=(univ : Finset (Fin W))) (fun k _ =>
    sum_le_sum (s:=(univ : Finset (Fin R))) (fun v _ =>
      completeSquare (x:=(count e σ r k v:ℝ)) (lam:= -lam k v) hA))
  simp only [neg_mul,neg_pow,Even.neg_pow (by decide : Even 2),sum_neg_distrib,
    sum_add_distrib,←mul_sum] at hsq
  rw [weightedCount e σ r lam] at hsq
  have hu := sum_le_sum (s:=univ) (fun j _ => hU (e (σ j)).1 j)
  rw [sum_add_distrib,sum_add_distrib,offsetSum e σ] at hu
  linarith only [hsq,hu]

/-- In a normalized integer mask, the residual monomial's power of 3
cannot be discarded: it contributes at least P-b to the valuation. -/
theorem mono3 {B : ℤ} (hB : B ≠ 0) {a b L P : ℕ} (hb : b ≤ P) :
    P-b ≤ padicValNat 3 (B^(L-a)*(-3:ℤ)^(P-b)).natAbs := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : (B^(L-a)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (pow_ne_zero _ hB)
  have h2 : ((-3:ℤ)^(P-b)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by positivity)
  rw [Int.natAbs_mul,padicValNat.mul h1 h2,
    show ((-3:ℤ)^(P-b)).natAbs = 3^(P-b) by rw [Int.natAbs_pow];rfl,
    padicValNat.pow]
  rw [padicValNat_self]
  omega
  all_goals norm_num
  
/-- Direct valuation certificate from the coupled lower dual. This is
valid for any grid, any odd exponent divisible by 3, and arbitrary block
sizes, not only the seven-block profile. -/
theorem coupledPrime3 {t u : ℕ} (hu : 3 ∣ u) (B : ℤ) (hB : B ≠ 0)
    (e : N27.Ix (N:=N) (S:=S)) (l m : Fin N → ℕ) (a b : ℕ)
    (ha : ∀ σ : Equiv.Perm (Fin N),a ≤ N27.L l (fun j => (e (σ j)).1))
    (hb : ∀ σ : Equiv.Perm (Fin N),b ≤ N27.P m (fun j => (e (σ j)).1))
    (hd : (N27.mat B t u e l m).det ≠ 0)
    (d : ℕ) (s : Fin W → ℝ) (lam : Fin W → Fin 3 → ℝ) (U : Fin N → ℝ)
    (hU : ∀ k j,U j ≤ (k.val:ℝ)*m j+s k+lam k (residue3 l j)) :
    ∃ D : ℤ, (N27.mat B t u e l m).det = B^a*(-3:ℤ)^b*D ∧ D ≠ 0 ∧
      (∑ j,U j)-(∑ k,(S k:ℝ)*s k)-
        (∑ k,∑ v,(lam k v)^2/(2*(1+geom 3 d)))-(b:ℝ)-
        (1+geom 3 d+2*d)*(N:ℝ)/2-
        ((∑ k,(S k:ℝ)^2)-N)/4-1 < padicValNat 3 D.natAbs := by
  let r := residue3 l
  let A := (1+geom 3 d)/2
  have hA : 0 < A := by dsimp [A,geom];positivity
  let C := (∑ j,U j)-(∑ k,(S k:ℝ)*s k)-
      (∑ k,∑ v,(lam k v)^2/(2*(1+geom 3 d)))-(b:ℝ)
  obtain ⟨D,hD,hD0,hgen⟩ := normalizedReal B t u e l m a b ha hb hB hd
  refine ⟨D,hD,hD0,?_⟩
  have hcert (σ : Equiv.Perm (Fin N)) :
      2*C-(1+geom 3 d+2*d)*(N:ℝ) ≤
        (residueReward 3 e σ r:ℝ)+2*padicValNat 3
        (B^(N27.L l (fun j => (e (σ j)).1)-a)*
          (-3:ℤ)^(N27.P m (fun j => (e (σ j)).1)-b)).natAbs := by
    have H := residueMonomialDual e σ r (fun j => (m j:ℝ)) U
      (fun k => (k.val:ℝ)) s lam A hA hU
    have he : (∑ j, ((e (σ j)).1.val:ℝ)*m j) =
        (N27.P m (fun j => (e (σ j)).1):ℝ) := by unfold N27.P;push_cast;simp [mul_comm]
    rw [he] at H
    have H' := rewardTable Nat.prime_three d e σ r
    have hp := mono3 (a:=a) (L:=N27.L l (fun j => (e (σ j)).1)) hB (hb σ)
    have hpr : ((N27.P m (fun j => (e (σ j)).1):ℕ):ℝ)-b ≤
        padicValNat 3 (B^(N27.L l (fun j => (e (σ j)).1)-a)*
          (-3:ℤ)^(N27.P m (fun j => (e (σ j)).1)-b)).natAbs := by
      have hpr' : (↑(N27.P m (fun j => (e (σ j)).1)-b):ℝ) ≤
          padicValNat 3 (B^(N27.L l (fun j => (e (σ j)).1)-a)*
            (-3:ℤ)^(N27.P m (fun j => (e (σ j)).1)-b)).natAbs := by exact_mod_cast hp
      rw [Nat.cast_sub (hb σ)] at hpr'
      exact hpr' 
    simp only [A,show 4*((1+geom 3 d)/2)=2*(1+geom 3 d) by ring] at H
    dsimp [C]
    linarith only [H,H',hpr]
  have hr : ∀ i j,r i = r j → l i%3 = l j%3 := fun i j h => congrArg Fin.val h
  have hh := hgen 3 Nat.prime_three 3 r (2*C-(1+geom 3 d+2*d)*(N:ℝ))
    (columnResidue (t:=t) hu l m r hr) hcert
  rw [factorialValAny Nat.prime_three e hD0,Nat.cast_add] at hh
  have hf := factorialUpperAny Nat.prime_three e
  norm_num at hf
  dsimp [C] at hh
  linarith only [hh,hf]
end Cubic850.N30
#print axioms Cubic850.N30.residueMonomialDual
#print axioms Cubic850.N30.coupledPrime3
