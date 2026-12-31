import CotasPrimas27
import PrimePower36

namespace Cubic850.N13V
open Finset Real N27
variable {n : ℕ}

/-- The extra contribution of the second factor of p in u. -/
theorem floorSix (e : Index n) {H p : ℕ} (hH : 0 < H) (hp : p.Prime) :
    (2/(H:ℝ)+1/((H:ℝ)*p)+1/((H:ℝ)*p^2)+1/((H:ℝ)*p^3)+1/((H:ℝ)*p^4)) *
      ((5.56*(5*n:ℝ)^2-5*(5*n:ℝ))/2) - 30*(5*n:ℝ) ≤
      (↑(∑ i, (2*((e i).2.val / H) + ((e i).2.val/H)/p + ((e i).2.val/H)/p^2 +
        ((e i).2.val/H)/p^3 + ((e i).2.val/H)/p^4 : ℕ)):ℝ) := by
  have ha := floorFive e hH hp
  have hb := floors e hH
  rw [sumaP e] at hb
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hc : ((5.56*(5*n:ℝ)^2-5*(5*n:ℝ))/2)/H ≤
      (↑(∑ i, (e i).2.val/H : ℕ):ℝ) + 5*(5*n:ℝ) := by
    apply (div_le_iff₀ hHr).mpr
    linarith only [hb]
  rw [show (2:ℝ)/H = 1/H+1/H by ring]
  simp only [two_mul,sum_add_distrib,Nat.cast_add] at ha ⊢
  simp only [add_mul,one_div,←div_eq_inv_mul] at ha ⊢
  linarith only [ha,hc]
  
theorem valFloor6 {H p u : ℕ} (e : Index n) {D : ℤ}
    (hH : 0 < H) (hp : p.Prime) (hu : p^2 ∣ u) (hD : D ≠ 0)
    (h : N27.gain u H e ∣ N27.fac e*D) :
    (2/(H:ℝ)+1/((H:ℝ)*p)+1/((H:ℝ)*p^2)+1/((H:ℝ)*p^3)+1/((H:ℝ)*p^4)) *
      ((5.56*(5*n:ℝ)^2-5*(5*n:ℝ))/2) - 30*(5*n:ℝ) ≤
      (padicValNat p (∏ i,(e i).2.val.factorial):ℝ) + padicValNat p D.natAbs := by
  exact (floorSix e hH hp).trans (by exact_mod_cast N27.lowerFourPower e hp hu hD h)

private theorem logarithm36 {p a b : ℕ} (h : 2^a ≤ p^b) :
    (a:ℝ)*log 2 ≤ b*log p := by
  have hh := log_le_log (by positivity : 0 < (2:ℝ)^a)
    (by exact_mod_cast h : (2:ℝ)^a ≤ (p:ℝ)^b)
  rwa [log_pow,log_pow] at hh

-- Generic valuation bound with numeric constants left in hypotheses,
-- so additional primes and widths do not require redoing the proof.
theorem contribution36 {p u H a b : ℕ} (e : Index n) {D : ℤ} {C R : ℝ}
    (hk : 25000 ≤ 5*n) (hp : p.Prime) (hu : p^2 ∣ u) (hH : 0 < H)
    (hD : D ≠ 0) (h : N27.gain u H e ∣ N27.fac e*D)
    (hb : 0 < b) (hlog : 2^a ≤ p^b)
    (hC : C ≤ (2/(H:ℝ)+1/((H:ℝ)*p)+1/((H:ℝ)*p^2)+1/((H:ℝ)*p^3)+1/((H:ℝ)*p^4)))
    (hP : 0 < (p:ℝ)-1)
    (hR : R ≤ (a:ℝ)/b*((C-1/((p:ℝ)-1))*(5.56/2) -
                          ((C-1/((p:ℝ)-1))*5/2+30)/25000))
    (hC' : 0 ≤ (C - 1 / ((p : ℝ) - 1)) * 5 / 2 + 30) :
    R*(5*n:ℝ)^2*log 2 ≤ padicValNat p D.natAbs * log p := by
  let K : ℝ := 5*n
  let F : ℝ := (5.56*K^2-5*K)/2
  let V : ℝ := padicValNat p D.natAbs
  let T : ℝ := padicValNat p (∏ i,(e i).2.val.factorial)
  have hK : 25000 ≤ K := by dsimp [K];exact_mod_cast hk
  have hF : 0 ≤ F := by dsimp [F];nlinarith only [hK,mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ K-1 by linarith)]
  have he := valFloor6 e hH hp hu hD h
  have hh : C*F-30*K ≤ T+V := by
    dsimp [F,K,T,V] at *
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hC hF) _).trans he
  have hpv : ((p:ℝ)-1)*T ≤ F := by
    have ht : ((↑(p-1:ℕ)):ℝ)*T ≤ (↑(∑ i,(e i).2.val:ℕ):ℝ) := by
      dsimp [T]
      exact_mod_cast N24.legendre24 hp univ (fun i => (e i).2.val)
    rw [Nat.cast_sub hp.pos, Nat.cast_one,sumaP e] at ht
    exact ht
  have hT : T ≤ F/((p:ℝ)-1) := (le_div_iff₀ hP).mpr (by linarith only [hpv])
  have hw : (C-1/((p:ℝ)-1))*F-30*K ≤ V := by
    rw [sub_mul,one_div,mul_comm ((p:ℝ)-1)⁻¹ F,←div_eq_mul_inv]
    linarith only [hh,hT]
  have hk2 : 25000*K ≤ K^2 := by nlinarith only [mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ K-25000 by linarith)]
  have hv : ((C-1/((p:ℝ)-1))*(5.56/2)-((C-1/((p:ℝ)-1))*5/2+30)/25000)*K^2 ≤ V := by
    have ht := mul_le_mul_of_nonneg_left hk2 (show 0 ≤ ((C-1/((p:ℝ)-1))*5/2+30)/25000 by positivity)
    dsimp [F] at hw
    ring_nf at ht hw ⊢
    linarith only [ht,hw]
  have ha0 : 0 ≤ (a:ℝ)/b := by positivity
  have hlog' : (a:ℝ)/b*log 2 ≤ log p := by
    have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
    have he := logarithm36 hlog
    apply le_of_mul_le_mul_right _ hbr
    calc
      _ = (a:ℝ)*log 2 := by field_simp
      _ ≤ _ := by linarith only [he]
  have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  calc
    _ ≤ ((a:ℝ)/b*((C-1/((p:ℝ)-1))*(5.56/2)-((C-1/((p:ℝ)-1))*5/2+30)/25000))*K^2*log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (sq_nonneg K)) h2
    _ = ((a:ℝ)/b*log 2)*(((C-1/((p:ℝ)-1))*(5.56/2)-((C-1/((p:ℝ)-1))*5/2+30)/25000)*K^2) := by ring
    _ ≤ ((a:ℝ)/b*log 2)*V := mul_le_mul_of_nonneg_left hv (mul_nonneg ha0 h2)
    _ ≤ _ := by
      rw [mul_comm _ V]
      exact mul_le_mul_of_nonneg_left hlog' (by dsimp [V];positivity)

end Cubic850.N13V
#print axioms Cubic850.N13V.contribution36
