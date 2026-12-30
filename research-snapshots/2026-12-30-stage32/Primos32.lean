import Perfil32
namespace Cubic850.N32
open Finset N29 N30
set_option maxHeartbeats 2000000
/-- The extra contribution of two short columns must be compensated by
the other two columns, even when some grid points are omitted. -/
theorem shortColumns {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4)
    (m : Id7 n → ℕ) (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) :
    4*(16.98*(n:ℝ))^2 ≤ ∑ v : Fin 4,((fiberSize l v:ℝ)-(700*n:ℝ)/4)^2 := by
  have hf (v : Fin 4) : fiberSize l v ≤ heights n v := by
    apply singleVariable (fun j => (l j).val) m (heights n) (fun j => (l j).isLt)
      (by simpa only [Fin.eta] using hm) hi l v v
    intro i he
    exact congrArg Fin.val he
  have h0 := hf 0
  have h3 := hf 3
  norm_num [heights] at h0 h3
  have h0' : (fiberSize l 0:ℝ) ≤ 158*(n:ℝ)+6 := by exact_mod_cast h0
  have h3' : (fiberSize l 3:ℝ) ≤ 158*(n:ℝ)+6 := by exact_mod_cast h3
  have hn' : 334 ≤ (n:ℝ) := by exact_mod_cast hn
  have hsum : (∑ v : Fin 4,(fiberSize l v:ℝ)) = 700*n := by exact_mod_cast fiberTotal l
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hsum ⊢
  simp only [show (Fin.succ (0:Fin 3):Fin 4)=1 by decide,
    show (Fin.succ (Fin.succ (0:Fin 2)):Fin 4)=2 by decide,
    show (Fin.succ (Fin.succ (Fin.succ (0:Fin 1))):Fin 4)=3 by decide] at hsum ⊢
  change _ ≤ ((fiberSize l 0:ℝ)-(700*n:ℝ)/4)^2+
    (((fiberSize l 1:ℝ)-(700*n:ℝ)/4)^2+
    (((fiberSize l 2:ℝ)-(700*n:ℝ)/4)^2+((fiberSize l 3:ℝ)-(700*n:ℝ)/4)^2))
  let A : ℝ := 16.98*n
  let X : ℝ := (fiberSize l 0:ℝ)-175*n
  let Y : ℝ := (fiberSize l 1:ℝ)-175*n
  let Z : ℝ := (fiberSize l 2:ℝ)-175*n
  let T : ℝ := (fiberSize l 3:ℝ)-175*n
  have hX : X ≤ -A := by dsimp [X,A];linarith
  have hT : T ≤ -A := by dsimp [T,A];linarith
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hsum' : X+Y+Z+T=0 := by
    dsimp [X,Y,Z,T]
    have hsum'' : (fiberSize l 0:ℝ)+fiberSize l 1+fiberSize l 2+fiberSize l 3 = 700*n := by
      convert hsum using 1 <;> ring
    linarith
  have hXT : X^2 ≥ A^2 := by nlinarith only [mul_nonneg (show 0 ≤ -X-A by linarith) (show 0 ≤ -X+A by linarith)]
  have hTT : T^2 ≥ A^2 := by nlinarith only [mul_nonneg (show 0 ≤ -T-A by linarith) (show 0 ≤ -T+A by linarith)]
  have hYZ : 2*A ≤ Y+Z := by linarith
  have hYZ' : (2*A)^2 ≤ (Y+Z)^2 := sq_le_sq' (by linarith) hYZ
  have h : 4*A^2 ≤ X^2+Y^2+Z^2+T^2 := by nlinarith only [hXT,hTT,hYZ',sq_nonneg (Y-Z)]
  dsimp [X,Y,Z,T,A] at h
  convert h using 1 <;> ring

/-- Simultaneous 3- and 5-adic certificates on every nonzero normalized
minor selected from the seven-block profile and four shifted columns. -/
theorem sevenPrimes {n t : ℕ} (e : Index7 n) (l : Id7 n → Fin 4)
    (m : Id7 n → ℕ) (B : ℤ)
    (hn : 334 ≤ n) (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) (hB : B ≠ 0)
    (a b : ℕ)
    (ha : ∀ σ : Equiv.Perm (Id7 n),a ≤ N27.L (fun j => (l j).val) (fun j => (e (σ j)).1))
    (hb : ∀ σ : Equiv.Perm (Id7 n),b ≤ N27.P (fun j => shifts n (l j)+m j) (fun j => (e (σ j)).1))
    (hd : (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0) :
    ∃ D : ℤ, (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det =
      B^a*(-3:ℤ)^b*D ∧ D ≠ 0 ∧
      0.107*(100*n:ℝ)^2 ≤ padicValNat 3 D.natAbs ∧
      0.2942*(100*n:ℝ)^2 ≤ padicValNat 5 D.natAbs := by
  classical
  let L : Id7 n → ℕ := fun j => (l j).val
  let M : Id7 n → ℕ := fun j => shifts n (l j)+m j
  let r := residue3 L
  have hn' : 334 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn2 : 334*(n:ℝ) ≤ (n:ℝ)^2 := by
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ n by positivity) (show (0:ℝ) ≤ n-334 by linarith)]
  obtain ⟨D,hD,hD0,hgen⟩ := normalizedReal B t 15 e L M a b ha hb hB hd
  refine ⟨D,hD,hD0,?_,?_⟩
  · have hc := variableCapacity3 L m (heights n) (fun j => (l j).isLt)
      (by simpa only [L,Fin.eta] using hm) hi
    norm_num [heights] at hc
    have hc' : 700*(n:ℝ) ≤ (fiberSize r 0:ℝ)+(192*(n:ℝ)+6)+(192*(n:ℝ)+6) := by
      dsimp [r];exact_mod_cast hc
    have hp : 82.6*(n:ℝ) ≤ (fiberSize r 0:ℝ)-700*(n:ℝ)/3 := by linarith only [hc',hn']
    have hsq : (82.6*(n:ℝ))^2 ≤ ((fiberSize r 0:ℝ)-700*(n:ℝ)/3)^2 :=
      sq_le_sq' (by linarith only [hp,hn']) hp
    let C : ℝ := (1+geom 3 8)*(91252*(n:ℝ)^2/3+3/14*(82.6*(n:ℝ))^2)-
      (1+geom 3 8+16)*(700*(n:ℝ))
    have hreward (σ : Equiv.Perm (Id7 n)) : C ≤ (residueReward 3 e σ r:ℝ) := by
      have he := rewardThree 8 e σ r (by decide)
      rw [sizesSq] at he
      push_cast at he
      norm_num only [Nat.cast_ofNat] at he
      have hpos : 0 ≤ 1+geom 3 8 := by norm_num [geom,sum_range_succ]
      dsimp [C]
      apply le_trans _ he
      have hs := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (3/14:ℝ) by norm_num)
      have hs' := mul_le_mul_of_nonneg_left (add_le_add_left hs (91252*(n:ℝ)^2/3)) hpos
      linarith only [hs']
    have hr : ∀ i j,r i = r j → L i%3 = L j%3 := fun i j h => congrArg Fin.val h
    have hh := hgen 3 Nat.prime_three 3 r C (columnResidue (t:=t) (u:=15) (by decide) L M r hr)
      (fun σ => (hreward σ).trans (le_add_of_nonneg_right (by positivity)))
    rw [factorialValAny Nat.prime_three e hD0,Nat.cast_add] at hh
    have hf := factorialUpperAny Nat.prime_three e
    rw [sizesSq] at hf
    dsimp [C] at hh
    push_cast at hf
    norm_num [geom,sum_range_succ] at hh hf
    nlinarith only [hh,hf,hn',hn2]
  · have hsq := shortColumns hn l m hm hi
    let C : ℝ := (1+geom 5 5)*(91252*(n:ℝ)^2/4+4*(16.98*(n:ℝ))^2/7)-
      (1+geom 5 5+10)*(700*(n:ℝ))
    have hreward (σ : Equiv.Perm (Id7 n)) : C ≤ (residueReward 5 e σ l:ℝ) := by
      have he := rewardColumns Nat.prime_five 5 e σ l (by decide) (by decide)
      rw [sizesSq] at he
      push_cast at he
      norm_num only [Nat.cast_ofNat] at he
      have hpos : 0 ≤ 1+geom 5 5 := by norm_num [geom,sum_range_succ]
      dsimp [C]
      apply le_trans _ he
      have hsq' := div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ) ≤ 7)
      have hs' := mul_le_mul_of_nonneg_left (add_le_add_left hsq' (91252*(n:ℝ)^2/4)) hpos
      linarith only [hs']
    have hr : ∀ i j,l i = l j → L i%5 = L j%5 := by intro i j h;dsimp [L];rw [h]
    have hh := hgen 5 Nat.prime_five 4 l C (columnResidue (t:=t) (u:=15) (by decide) L M l hr)
      (fun σ => (hreward σ).trans (le_add_of_nonneg_right (by positivity)))
    rw [factorialValAny Nat.prime_five e hD0,Nat.cast_add] at hh
    have hf := factorialUpperAny Nat.prime_five e
    rw [sizesSq] at hf
    dsimp [C] at hh
    push_cast at hf
    norm_num [geom,sum_range_succ] at hh hf
    nlinarith only [hh,hf,hn',hn2]

end Cubic850.N32
#print axioms Cubic850.N32.sevenPrimes
