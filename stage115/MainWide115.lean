import CrtWide115
import LeftWide115
import MidWide115
import RightWide115

/-! All powers of all primes of u D E can be enforced at once.
The representatives depend on the precision. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 5888

theorem combineWide115 {a k m t : ℕ} (hk : 0<k) (hm : 0<m) (hc : a.Coprime m)
    (hp : pool114 34668545 1 ∣ (a*m)^24)
    (h : fullMix114 (a^k) m) (ht : t ≡ 1 [MOD m]) (n B : ℕ)
    (he : a^(24*(n+1))∣t) :
    ∃ i : ℕ, B ≤ i ∧ a^i ≡ t [MOD (pool114 34668545 1)^n] := by
  let L := 24*(n+1)
  obtain ⟨i,hi,hu⟩ := matchModel115 hk hm h ht L (B+L)
  refine ⟨i,by omega,?_⟩
  have ha : a^i ≡ t [MOD a^L] :=
    (pow_dvd_pow a (show L ≤ i by omega)).modEq_zero_nat.trans he.modEq_zero_nat.symm
  have hs := (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left L).pow_right L)).mp ⟨ha,hu⟩
  rw [←mul_pow] at hs
  have hh := pow_dvd_pow_of_dvd hp n
  rw [←pow_mul] at hh
  exact hs.of_dvd (hh.trans (pow_dvd_pow _ (by unfold L;omega)))

theorem mainWide115 (n B : ℕ) :
    ∃ x i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
      53^i ≡ poly112 x 34668545 1 0 [MOD (pool114 34668545 1)^n] ∧
      34668544^j ≡ poly112 x 34668545 1 1 [MOD (pool114 34668545 1)^n] ∧
      1308247^k ≡ poly112 x 34668545 1 2 [MOD (pool114 34668545 1)^n] ∧
      53∣x ∧ 5888∣x+1 ∧ 1308247∣x+2 := by
  obtain ⟨x,h5,h2,hr,e0,e1,e2⟩ := crtWide115 (24*(n+1)) (by omega)
  have t0 : poly112 x 34668545 1 0 ≡ 1 [MOD 33381294713092640] := by
    have hm : 33381294713092640∣34668545*((x+1)*(x+2)) :=
      Nat.mul_dvd_mul (dvd_refl 34668545) (Nat.mul_dvd_mul ((show 736∣5888 by decide).trans h2) hr)
    simpa only [zero_add] using hm.modEq_zero_nat.add_right 1
  have t1 : poly112 x 34668545 1 1 ≡ 1 [MOD 2403816059502595] := by
    have hm : 2403816059502595∣34668545*(x*(x+2)) :=
      Nat.mul_dvd_mul (dvd_refl 34668545) (Nat.mul_dvd_mul h5 hr)
    simpa only [zero_add] using hm.modEq_zero_nat.add_right 1
  have t2 : poly112 x 34668545 1 2 ≡ 1 [MOD 2704701206720] := by
    have hm : 2704701206720∣34668545*(x*(x+1)) :=
      Nat.mul_dvd_mul (dvd_refl 34668545) (Nat.mul_dvd_mul h5 ((show 1472∣5888 by decide).trans h2))
    simpa only [zero_add] using hm.modEq_zero_nat.add_right 1
  obtain ⟨i,hi,ei⟩ := combineWide115 (by decide) (by decide) (by decide) (by decide)
    leftWide115 t0 n B e0
  obtain ⟨j,hj,ej⟩ := combineWide115 (by decide) (by decide) (by decide) (by decide)
    midWide115 t1 n B e1
  obtain ⟨k,hk,ek⟩ := combineWide115 (by decide) (by decide) (by decide) (by decide)
    rightWide115 t2 n B e2
  exact ⟨x,i,j,k,hi,hj,hk,ei,ej,ek,h5,h2,hr⟩

end Stage115
