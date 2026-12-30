import Orden31
import CotaGeneral27
import DualFin28

namespace Cubic850.N31
open Finset Matrix Real N30 N13V Momentos26
set_option maxHeartbeats 1500000

/-- All three valuations of a nonzero integer contribute with their exact
logarithmic weights. -/
theorem threeLog {D : ℤ} (hD : D ≠ 0) :
    (padicValNat 2 D.natAbs:ℝ)*log 2 +
    (padicValNat 3 D.natAbs:ℝ)*log 3 +
    (padicValNat 5 D.natAbs:ℝ)*log 5 ≤ log |(D:ℝ)| := by
  have hd : (2:ℤ)^(padicValNat 2 D.natAbs) ∣ D := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa [Int.natAbs_pow] using (pow_padicValNat_dvd (p:=2) (n:=D.natAbs))
  simpa using (combine35 (s:=padicValNat 2 D.natAbs) (z:=0) (Z:=1)
    (by decide : Odd (1:ℤ)) hD (by simpa using hd))

/-- The arithmetic lower dual and the real determinant share exactly
the same minimum monomial exponent. It cancels without any approximation. -/
theorem cancelLog {D : ℤ} (hD : D ≠ 0) {X Q : ℝ} (hQ : 0 < Q)
    {a b : ℕ} (he : |(D:ℝ)| = |X| * Q^a / 3^b)
    {A C E : ℝ}
    (h2 : A ≤ padicValNat 2 D.natAbs) (h3 : C-b < padicValNat 3 D.natAbs)
    (h5 : E ≤ padicValNat 5 D.natAbs) :
    A*log 2 + C*log 3 + E*log 5 < log |X| + a*log Q := by
  have hD' : |(D:ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hD)
  have hX : |X| ≠ 0 := by intro hn;apply hD';rw [he,hn];simp
  have hh := congrArg log he
  rw [log_div (mul_ne_zero hX (pow_ne_zero _ hQ.ne')) (by positivity),
    log_mul hX (pow_ne_zero _ hQ.ne'),log_pow,log_pow] at hh
  have h2' := mul_le_mul_of_nonneg_right h2 (log_nonneg (by norm_num : (1:ℝ)≤2))
  have h3' := mul_lt_mul_of_pos_right h3 (log_pos (by norm_num : (1:ℝ)<3))
  have h5' := mul_le_mul_of_nonneg_right h5 (log_nonneg (by norm_num : (1:ℝ)≤5))
  linarith only [threeLog hD,hh,h2',h3',h5']

/-- The lower bound on the unnormalized real determinant after coupling:
there is no minimum transport term anywhere in the conclusion. -/
theorem coupledWindow15 {n t c : ℕ} (e : Index7 n) (l : Id7 n → Fin 4)
    (m : Id7 n → ℕ) (B : ℤ)
    (hn : 339 ≤ n) (hc : 1152*n ≤ c) (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) (hB : B ≠ 0) (ho : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (hd : (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0)
    (d : ℕ) (s : Fin 7 → ℝ) (lam : Fin 7 → Fin 3 → ℝ) (U : Id7 n → ℝ)
    (hU : ∀ k j,U j ≤ (k.val:ℝ)*(shifts n (l j)+m j)+s k+lam k (N29.residue3 (fun j => (l j).val) j)) :
    let L : Id7 n → ℕ := fun j => (l j).val
    let M : Id7 n → ℕ := fun j => shifts n (l j)+m j
    let C : ℝ := (∑ j,U j)-(∑ k,(sizes n k:ℝ)*s k)-
      (∑ k,∑ v,(lam k v)^2/(2*(1+N29.geom 3 d)))-
      (1+N29.geom 3 d+2*d)*(700*n:ℝ)/2-
      ((∑ k,(sizes n k:ℝ)^2)-(700*n:ℝ))/4-1
    ∃ (τ : Equiv.Perm (Id7 n)),
      (∀ σ,dotAny e L σ ≤ dotAny e L τ) ∧
      43.952*(100*n:ℝ)^2*log 2 + C*log 3 + 0.292*(100*n:ℝ)^2*log 5 <
      log |(inter e (fun j => t*L j+15*M j)
        (fun j => (B:ℝ)⁻¹^(L j)*(-3:ℝ)^(M j))).det| +
        (dotAny e L τ:ℝ)*log |(B:ℝ)| := by
  intro L M C
  obtain ⟨τ,υ,D,hmax,hmin,hD,hmat,habs,h2,h3,h5,hlo⟩ :=
    sevenWindowArithmetic e l m B hn hc hm hi hB ho hcon hd
  let a := (∑ j,L j*6)-dotAny e L τ
  let b := dotAny e M υ
  have ha (σ : Equiv.Perm (Id7 n)) : a ≤ N27.L L (fun j => (e (σ j)).1) := by
    have hh := dotTotal e L σ
    have h := hmax σ
    change dotAny e L σ ≤ dotAny e L τ at h
    change _ + dotAny e L σ = ∑ j,L j*6 at hh
    dsimp [a]
    omega
  have hb (σ : Equiv.Perm (Id7 n)) : b ≤ N27.P M (fun j => (e (σ j)).1) := hmin σ
  obtain ⟨D',hD',hD0,hv⟩ := coupledPrime3 (t:=t) (u:=15) (by decide) B hB e L M a b ha hb hd d s lam U (by simpa [L,M,Nat.cast_add] using hU)
  have hEq : D = D' := by
    apply mul_left_cancel₀ (a:=B^a*(-3:ℤ)^b) (mul_ne_zero (pow_ne_zero _ hB) (by positivity))
    exact hmat.symm.trans hD'
  rw [←hEq] at hv
  have hv' : C-(b:ℝ) < padicValNat 3 D.natAbs := by
    dsimp [C]
    push_cast at hv
    linarith only [hv]
  exact ⟨τ,hmax,cancelLog hD (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) habs h2 hv' h5⟩

end Cubic850.N31
#print axioms Cubic850.N31.cancelLog
#print axioms Cubic850.N31.coupledWindow15
