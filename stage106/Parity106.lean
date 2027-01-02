import Minus103

/-! The two nontrivial complementary divisors of x³ with residues
−1 and +1 modulo x+1 must be cubes of consecutive numbers. -/
namespace Stage106
open Stage98 Stage103
set_option maxHeartbeats 1500000

private theorem coeff106 {X k l : ℕ} (hX : 1<X) (hk : 1<k) (hl : 1≤l)
    (he : k*l*X+k+3*X=X^2+3+l) : k=l+3 ∧ X=k*l+3 := by
  have ha : k<X := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right l h
    have h2 := Nat.mul_le_mul_right X h1
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
    rw [hr] at he h2
    nlinarith [Nat.mul_le_mul_right r (show 1≤X^2 by nlinarith)]
  have hb : l+3<X := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right X h
    have h2 := Nat.mul_le_mul_right X (Nat.mul_le_mul_right l hk)
    nlinarith
  have h : k ≡ 3+l [MOD X] := by
    calc
      _ ≡ k*l*X+k+3*X [MOD X] := by
        simpa using (((dvd_mul_left X (k*l)).modEq_zero_nat.add_right k).add
          (dvd_mul_left X 3).modEq_zero_nat).symm
      _ = X^2+3+l := he
      _ ≡ 3+l [MOD X] := by
        simpa using (((dvd_pow_self X (by decide : 2≠0)).modEq_zero_nat.add_right 3).add_right l)
  have heq : k=3+l := by
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt (by omega : 3+l<X)] at h
  refine ⟨by omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0<X)
  nlinarith

theorem cubeFactors106 {x u v : ℕ} (hx : 0<x) (hu : x<u) (hv : 1<v)
    (he : x^3=u*v) (hc : x+1∣u+1) :
    ∃ a : ℕ, 1<a ∧ x=a*(a+1) ∧ u=(a+1)^3 ∧ v=a^3 := by
  obtain ⟨k,hk⟩ := hc
  have hk0 : 1<k := by
    by_contra! h
    have ht := Nat.mul_le_mul_left (x+1) h
    rw [mul_one,←hk] at ht
    omega
  have hd : x+1 ∣ v-1 := by
    have h1 : x+1 ∣ x^3+1 := by
      refine ⟨x^2+1-x,?_⟩
      rw [Nat.mul_sub]
      apply Nat.eq_sub_of_add_eq
      ring
    have h2 : x+1 ∣ (u+1)*v := dvd_mul_of_dvd_left ⟨k,hk⟩ _
    rw [add_mul,←he,one_mul] at h2
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h2 h1
  obtain ⟨l,hl⟩ := hd
  have hl' : v=(x+1)*l+1 := by omega
  have hl0 : 1≤l := by
    by_contra! h
    rw [show l=0 by omega,mul_zero] at hl'
    omega
  have hkl : k*l*(x+1)+k+3*(x+1)=(x+1)^2+3+l := by
    have h1 : ((x+1)*k)*((x+1)*l+1)=x^3+v := by
      rw [←hk,←hl', add_mul,one_mul,←he]
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0<x+1)
    linarith only [h1,hl']
  obtain ⟨hkv,hxv⟩ := coeff106 (by omega) hk0 hl0 hkl
  rw [hkv] at hxv hk
  have h : x=(l+1)*(l+2) := by linarith only [hxv]
  rw [h] at hk hl'
  exact ⟨l+1,by omega,h,by linarith only [hk],by linarith only [hl']⟩

theorem leftFree106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (h0 : y∣x^3) : False := by
  obtain ⟨v,hv⟩ := h0
  have hv1 : 1<v := by
    have hv0 := Nat.pos_of_mul_pos_left (a:=y) (show 0<y*v by rw [←hv]; positivity)
    by_contra! h
    rw [show v=1 by omega,mul_one] at hv
    exact rankTwo98 hx hxy hs (by decide : 0≤2) (by decide : 0<3) (by decide : 0<1)
      (by simpa using hv)
  obtain ⟨a,ha,ha',hu,_⟩ := cubeFactors106 hx hxy hv1 hv hc
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha.ne'
  have hpx : p∣x := ha'.symm ▸ dvd_mul_of_dvd_left hpa (a+1)
  have hpy := (hs 0 (by decide) p hp).mp hpx
  rw [Nat.add_zero,hu] at hpy
  exact hp.not_dvd_one ((Nat.dvd_add_right hpa).mp (hp.dvd_of_dvd_pow hpy))

end Stage106
