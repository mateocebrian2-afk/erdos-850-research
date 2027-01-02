import Main108

/-! A rank-free test with an arbitrary positive cofactor. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2000000

theorem scaledProduct108 {x t a c D : ℕ} (hx : 6≤x)
    (ha : 2*a=2+t*(x+1)*(x+2)) (hc : 2*c=2+t*x*(x+1))
    (hd : t+1∣D*(a*c)) : t+1∣x*(x+2)*(D*((x-1)*(x+3))) := by
  have h1 : 2*a ≡ t*(x*(x+3)) [MOD t+1] := by
    rw [ha,show 2+t*(x+1)*(x+2)=2*(t+1)+t*(x*(x+3)) by ring]
    simpa only [zero_add] using (dvd_mul_left (t+1) 2).modEq_zero_nat.add_right (t*(x*(x+3)))
  have h2 : 2*c ≡ t*((x-1)*(x+2)) [MOD t+1] := by
    have hh : x-1+1=x := by omega
    rw [hc,show 2+t*x*(x+1)=2*(t+1)+t*((x-1)*(x+2)) by
      linarith only [congrArg (t*(x+2)* ·) hh]]
    simpa only [zero_add] using (dvd_mul_left (t+1) 2).modEq_zero_nat.add_right (t*((x-1)*(x+2)))
  have h3 := (((h1.mul h2).mul_left D).dvd_iff (dvd_refl _)).mp (show t+1∣D*(2*a*(2*c)) by
    rw [show D*(2*a*(2*c))=4*(D*(a*c)) by ring];exact dvd_mul_of_dvd_right hd _)
  rw [show D*(t*(x*(x+3))*(t*((x-1)*(x+2))))=t^2*(x*(x+2)*(D*((x-1)*(x+3)))) by ring] at h3
  exact ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)).symm.pow_right 2).dvd_of_dvd_mul_left h3

private theorem factorOut108 {U D a : ℕ} (hu : 0<U) (h : U∣D*a) : U/U.gcd D∣a := by
  have hg := Nat.gcd_pos_of_pos_left D hu
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left U D),Nat.mul_div_cancel' (Nat.gcd_dvd_right U D)]
  exact h

theorem residual108 {x t G U V A C D : ℕ} (hx : 6≤x) (hg : 6≤G) (hu : 0<U)
    (hD : 0<D) (hE : t+1=G*U) (hH : x*(x+2)=G*V) (hc : U.Coprime V)
    (ha : 2*A=2+t*(x+1)*(x+2)) (hb : 2*C=2+t*(x+1)*x)
    (hs : ∀ p : ℕ, p.Prime → p∣A*C → p∣G)
    (hd : t+1∣D*(A*C)) :
    U≤D*(x+3) ∧ (3∣x+1 ∨ ¬3∣t+1 → U≤D) := by
  have h := scaledProduct108 hx ha (by rw [mul_right_comm _ x];exact hb) hd
  rw [hE,hH,mul_assoc] at h
  have hd' := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<G) h)
  let W := U/U.gcd D
  have hw : W∣(x-1)*(x+3) := factorOut108 hu hd'
  have hw' : W∣A*C := factorOut108 hu ((show U∣t+1 by rw [hE];exact dvd_mul_left _ _).trans hd)
  have he : U.gcd D * W = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hW : 0<W := Nat.pos_of_mul_pos_left (a:=U.gcd D) (by rwa [he])
  have hg' := Nat.le_of_dvd hD (Nat.gcd_dvd_right U D)
  by_cases h1 : W=1
  · rw [h1,mul_one] at he
    exact ⟨le_trans (by omega : U≤D) (Nat.le_mul_of_pos_right _ (by omega)),fun _ => by omega⟩
  have hp3 (p : ℕ) (hp : p.Prime) (hpw : p∣W) : p=3 := by
    have hh := (hs p hp (hpw.trans hw')).trans (dvd_mul_right G V)
    have heq : G*V=(x-1)*(x+3)+3 := by
      rw [←hH]
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hx
      rw [hk,show 6+k-1=5+k by omega]
      ring
    rw [heq] at hh
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((Nat.dvd_add_right (hpw.trans hw)).mp hh)
  obtain ⟨n,hn,hen⟩ := pureSupport98 (by omega : 1<W) hp3
  have hsmall := (smallEdge108 hx hg hen hw hH).1
  refine ⟨he ▸ Nat.mul_le_mul hg' hsmall,?_⟩
  have h3 := hs 3 Nat.prime_three ((show 3∣W by rw [hen];exact dvd_pow_self _ hn.ne').trans hw')
  rintro (h3x|h3t)
  · have hh := h3.trans (show G∣x*(x+2) by rw [hH]; exact dvd_mul_right _ _)
    rcases Nat.prime_three.dvd_mul.mp hh with h|h <;> omega
  exact (h3t (h3.trans (show G∣t+1 by rw [hE];exact dvd_mul_right _ _))).elim
end Stage108
