import Aplicacion29
import ValuacionesDoble27
namespace Cubic850.N29
open Finset Real N13V
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

theorem factorialVal {p n : ℕ} (hp : p.Prime) (e : Index n) {D : ℤ} (hD : D ≠ 0) :
    padicValNat p (N27.fac e*D).natAbs =
      padicValNat p (∏ i,(e i).2.val.factorial)+padicValNat p D.natAbs := by
  letI : Fact p.Prime := ⟨hp⟩
  classical
  unfold N27.fac
  rw [←Nat.cast_prod,Int.natAbs_mul,Int.natAbs_natCast,padicValNat.mul
    (prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)) (Int.natAbs_ne_zero.mpr hD)]

theorem factorialUpper {p n : ℕ} (hp : p.Prime) (e : Index n) :
    ((p:ℝ)-1)*padicValNat p (∏ i,(e i).2.val.factorial) ≤
      (5.56*(5*n:ℝ)^2-5*(5*n:ℝ))/2 := by
  have ht : ((↑(p-1:ℕ)):ℝ)*padicValNat p (∏ i,(e i).2.val.factorial) ≤
      (↑(∑ i,(e i).2.val:ℕ):ℝ) := by
    exact_mod_cast N24.legendre24 hp univ (fun i => (e i).2.val)
  rw [Nat.cast_sub hp.pos,Nat.cast_one,sumaP e] at ht
  exact ht

theorem squareSizes (n : ℕ) : ∑ k : Fin 5,(size n k:ℝ)^2 = 5.56*(5*n:ℝ)^2 := by
  norm_num [Fin.sum_univ_succ,size]
  ring

/-- Concrete simultaneous valuations on the complete normalized four-column
minor. This improves the old uniform-width estimate at p=3. -/
theorem fourPrime {n t : ℕ} (e : Index n) (l m : Id n → ℕ) (B : ℤ)
    (hk : 30000 ≤ 5*n) (hl : ∀ j,l j < 4)
    (hm : ∀ j,m j < gridHeight 5 (5*n) 4)
    (hi : Function.Injective (fun j => (l j,m j))) (hB : B ≠ 0)
    (hd : (N27.mat B t 15 e l m).det ≠ 0)
    (a b : ℕ)
    (ha : ∀ σ : Equiv.Perm (Id n),a ≤ N27.L l (fun j => (e (σ j)).1))
    (hb : ∀ σ : Equiv.Perm (Id n),b ≤ N27.P m (fun j => (e (σ j)).1)) :
    ∃ D : ℤ, (N27.mat B t 15 e l m).det = B^a*(-3:ℤ)^b*D ∧ D ≠ 0 ∧
      0.152*(5*n:ℝ)^2 ≤ padicValNat 3 D.natAbs ∧
      0.17*(5*n:ℝ)^2 ≤ padicValNat 5 D.natAbs := by
  classical
  let K : ℝ := 5*n
  have hK : 30000 ≤ K := by dsimp [K];exact_mod_cast hk
  have hK0 : 0 ≤ K := by linarith
  have hK2 : 30000*K ≤ K^2 := by nlinarith only [mul_nonneg hK0 (show 0 ≤ K-30000 by linarith)]
  let r := residue3 l
  let r5 : Id n → Fin 4 := fun j => ⟨l j,hl j⟩
  obtain ⟨D,hD,hD0,hgen⟩ := normalizedReal B t 15 e l m a b ha hb hB hd
  refine ⟨D,hD,hD0,?_,?_⟩
  · have hJ : (gridHeight 5 (5*n) 4:ℝ) ≤ 5/4*K+5 := by
      have hh : 4*gridHeight 5 (5*n) 4 ≤ 5*(5*n)+20 := by unfold gridHeight;omega
      have hhr : 4*(gridHeight 5 (5*n) 4:ℝ) ≤ 5*(5*n:ℝ)+20 := by exact_mod_cast hh
      dsimp [K];linarith
    have hc := capacityThree l m hl hm hi
    have hc' : 5*K ≤ (fiberSize r 0:ℝ)+2*(gridHeight 5 (5*n) 4:ℝ) := by
      dsimp [K,r];exact_mod_cast hc
    have hpop : 0.833*K ≤ (fiberSize r 0:ℝ)-5*K/3 := by linarith only [hc',hJ,hK]
    have hsq : (0.833*K)^2 ≤ ((fiberSize r 0:ℝ)-5*K/3)^2 := by
      exact sq_le_sq' (by linarith only [hpop,hK]) hpop
    let C : ℝ := (1+geom 3 6)*(5.56*K^2/3+3/10*(0.833*K)^2)-
      (1+geom 3 6+12)*(5*K)
    have hreward (σ : Equiv.Perm (Id n)) : C ≤ (residueReward 3 e σ r:ℝ) := by
      have he := rewardThree 6 e σ r (by decide)
      rw [squareSizes] at he
      simp only [Nat.cast_ofNat,Nat.cast_mul] at he
      change (1+geom 3 6)*(5.56*K^2/3+3/(2*5)*((fiberSize r 0:ℝ)-5*K/3)^2) -
        (1+geom 3 6+2*6)*(5*K) ≤ _ at he
      have hpos : 0 ≤ 1+geom 3 6 := by norm_num [geom,sum_range_succ]
      dsimp [C]
      apply le_trans _ he
      have hsq' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (3/10:ℝ) by norm_num)
      have hsq'' := mul_le_mul_of_nonneg_left (add_le_add_left hsq' (5.56*K^2/3)) hpos
      linarith only [hsq'']
    have hr : ∀ i j,r i = r j → l i%3 = l j%3 := fun i j h => congrArg Fin.val h
    have hh := hgen 3 Nat.prime_three 3 r C (columnResidue (t:=t) (u:=15) (by decide) l m r hr)
      (fun σ => (hreward σ).trans (le_add_of_nonneg_right (by positivity)))
    rw [factorialVal Nat.prime_three e hD0,Nat.cast_add] at hh
    have hf := factorialUpper Nat.prime_three e
    dsimp [C] at hh
    change (3-1:ℝ)*padicValNat 3 (∏ i,(e i).2.val.factorial) ≤ (5.56*K^2-5*K)/2 at hf
    norm_num [geom,sum_range_succ] at hh hf
    change 0.152*K^2 ≤ _
    nlinarith only [hh,hf,hK,hK2]
  · let C : ℝ := (1+geom 5 6)*(5.56*K^2/4)-(1+geom 5 6+12)*(5*K)
    have hreward (σ : Equiv.Perm (Id n)) : C ≤ (residueReward 5 e σ r5:ℝ) := by
      have he := rewardUniform Nat.prime_five 6 e σ r5 (by decide)
      rw [squareSizes] at he
      simp only [Nat.cast_mul,Nat.cast_ofNat] at he
      norm_num only [show (2*6:ℝ)=12 by norm_num] at he
      dsimp only [C,K]
      convert he using 1 <;> ring
    have hr : ∀ i j,r5 i = r5 j → l i%5 = l j%5 := by
      intro i j h
      have hh : l i = l j := congrArg Fin.val h
      rw [hh]
    have hh := hgen 5 Nat.prime_five 4 r5 C (columnResidue (t:=t) (u:=15) (by decide) l m r5 hr)
      (fun σ => (hreward σ).trans (le_add_of_nonneg_right (by positivity)))
    rw [factorialVal Nat.prime_five e hD0,Nat.cast_add] at hh
    have hf := factorialUpper Nat.prime_five e
    dsimp [C] at hh
    change (5-1:ℝ)*padicValNat 5 (∏ i,(e i).2.val.factorial) ≤ (5.56*K^2-5*K)/2 at hf
    norm_num [geom,sum_range_succ] at hh hf
    change 0.17*K^2 ≤ _
    nlinarith only [hh,hf,hK,hK2]

end Cubic850.N29
#print axioms Cubic850.N29.fourPrime
