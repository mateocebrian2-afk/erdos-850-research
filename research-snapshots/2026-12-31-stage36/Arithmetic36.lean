import Floor36
import Binary36
import ValuacionesDoble27

namespace Cubic850.N13V
open Finset Real
variable {n t c : ℕ}

theorem binaria36 {u : ℕ} {B : ℤ} (hb : Odd B) (hu : Odd u)
    (h : B^u * (-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (e : Index n) (l m : Id n → ℕ) (hk : 25000 ≤ 5*n) (hc : 46*n ≤ c) :
    ∃ s z : ℕ, (2:ℤ)^s ∣ (2:ℤ)^z * (matB B t u e l m).det ∧
      21.80*(5*n:ℝ)^2 ≤ (s:ℝ)-z := by
  obtain ⟨G,f,hi,hd⟩ := weights13 hb hu h e l m (7*n)
  exact ⟨_,_,hd,lowerB36 e hk hc hi⟩

theorem prime9H2 (e : Index n) {D : ℤ} (hk : 25000 ≤ 5*n) (hD : D ≠ 0)
    (h : N27.gain 9 2 e ∣ N27.fac e*D) :
    3.28*(5*n:ℝ)^2*log 2 ≤ padicValNat 3 D.natAbs*log 3 := by
  apply contribution36 (a:=19) (b:=12) (C:=101/81) e hk (by decide)
    (by decide) (by decide) hD h <;> norm_num

theorem prime9H3 (e : Index n) {D : ℤ} (hk : 25000 ≤ 5*n) (hD : D ≠ 0)
    (h : N27.gain 9 3 e ∣ N27.fac e*D) :
    1.45*(5*n:ℝ)^2*log 2 ≤ padicValNat 3 D.natAbs*log 3 := by
  apply contribution36 (a:=19) (b:=12) (C:=202/243) e hk (by decide)
    (by decide) (by decide) hD h <;> norm_num

theorem arithmetic9H2 {B Z D : ℤ} (ho : Odd B) (h : B^9*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (e : Index n) (l m : Id n → ℕ) (hk : 25000 ≤ 5*n) (hc : 46*n ≤ c)
    (hZ : Odd Z) (hD : D ≠ 0) (hd : (matB B t 9 e l m).det=Z*D)
    (hgain : N27.gain 9 2 e ∣ N27.fac e*D) :
    25.08*(5*n:ℝ)^2*log 2 ≤ log |(D:ℝ)| := by
  obtain ⟨s,z,hd',hl⟩ := binaria36 ho (by decide : Odd (9:ℕ)) h e l m hk hc
  rw [hd] at hd'
  have hZ' : ¬ (2:ℤ) ∣ Z := fun h => (Int.not_even_iff_odd.mpr hZ) (even_iff_two_dvd.mpr h)
  have hcomb := N24.combined (p:=3) (by decide) (by decide) hZ' hD hd'
  have hp := prime9H2 e hk hD hgain
  norm_num only [Nat.cast_ofNat] at hcomb
  linarith only [hcomb,hp,mul_le_mul_of_nonneg_right hl (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem arithmetic9H3 {B Z D : ℤ} (ho : Odd B) (h : B^9*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (e : Index n) (l m : Id n → ℕ) (hk : 25000 ≤ 5*n) (hc : 46*n ≤ c)
    (hZ : Odd Z) (hD : D ≠ 0) (hd : (matB B t 9 e l m).det=Z*D)
    (hgain : N27.gain 9 3 e ∣ N27.fac e*D) :
    23.25*(5*n:ℝ)^2*log 2 ≤ log |(D:ℝ)| := by
  obtain ⟨s,z,hd',hl⟩ := binaria36 ho (by decide : Odd (9:ℕ)) h e l m hk hc
  rw [hd] at hd'
  have hZ' : ¬ (2:ℤ) ∣ Z := fun h => (Int.not_even_iff_odd.mpr hZ) (even_iff_two_dvd.mpr h)
  have hcomb := N24.combined (p:=3) (by decide) (by decide) hZ' hD hd'
  have hp := prime9H3 e hk hD hgain
  norm_num only [Nat.cast_ofNat] at hcomb
  linarith only [hcomb,hp,mul_le_mul_of_nonneg_right hl (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
end Cubic850.N13V
#print axioms Cubic850.N13V.prime9H2
#print axioms Cubic850.N13V.prime9H3
#print axioms Cubic850.N13V.arithmetic9H2
#print axioms Cubic850.N13V.arithmetic9H3
