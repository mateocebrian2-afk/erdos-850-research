import Cost108

/-! Recover the 3-primary residue of the endpoint shift. -/
namespace Stage109
open Stage95 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 1900000

private theorem factorOutFree109 {U D a : ℕ} (hu : 0<U) (h : U∣D*a) : U/U.gcd D∣a := by
  have hg := Nat.gcd_pos_of_pos_left D hu
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left U D),Nat.mul_div_cancel' (Nat.gcd_dvd_right U D)]
  exact h

theorem splitFree109 {x t G U V A C D : ℕ} (hx : 6≤x) (hg : 0<G) (hu : 0<U)
    (hD : 0<D) (hE : t+1=G*U) (hH : x*(x+2)=G*V) (hc : U.Coprime V)
    (ha : 2*A=2+t*(x+1)*(x+2)) (hb : 2*C=2+t*(x+1)*x)
    (hs : ∀ p : ℕ, p.Prime → p∣A*C → p∣G)
    (hd : t+1∣D*(A*C)) :
    U≤D ∨ ∃ W : ℕ, 3∣W ∧ 3∣G ∧ W∣U ∧ U≤D*W ∧ W≤x+3 ∧
      (W∣x-1 ∨ W∣x+3) := by
  have h := scaledProduct108 hx ha (by rw [mul_right_comm _ x];exact hb) hd
  rw [hE,hH,mul_assoc] at h
  have hd' := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<G) h)
  let W := U/U.gcd D
  have hw : W∣(x-1)*(x+3) := factorOutFree109 hu hd'
  have hw' : W∣A*C := factorOutFree109 hu ((show U∣t+1 by rw [hE];exact dvd_mul_left _ _).trans hd)
  have he : U.gcd D * W = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hW : 0<W := Nat.pos_of_mul_pos_left (a:=U.gcd D) (by rwa [he])
  have hg' := Nat.le_of_dvd hD (Nat.gcd_dvd_right U D)
  by_cases h1 : W=1
  · rw [h1,mul_one] at he
    exact Or.inl (by omega)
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
  have hw3 : 3∣W := by rw [hen];exact dvd_pow_self _ hn.ne'
  have hg3 := hs 3 Nat.prime_three (hw3.trans hw')
  have hside : W∣x-1 ∨ W∣x+3 := by
    rw [hen] at hw ⊢
    by_cases h : 3∣x-1
    · exact Or.inl (((Nat.prime_three.coprime_iff_not_dvd.mpr
        (by omega : ¬3∣x+3)).pow_left n).dvd_of_dvd_mul_right hw)
    exact Or.inr (((Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left n).dvd_of_dvd_mul_left hw)
  have hwle : W≤x+3 := by
    rcases hside with hx'|hx'
    · have := Nat.le_of_dvd (by omega : 0<x-1) hx';omega
    exact Nat.le_of_dvd (by omega) hx'
  exact Or.inr ⟨W,hw3,hg3,by rw [←he];exact dvd_mul_left _ _,by
    linarith only [he,Nat.mul_le_mul_right W hg'],hwle,hside⟩
end Stage109
