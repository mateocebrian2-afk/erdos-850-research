import PairProbe113

/-!
Fix X = 56. The three bases are 2^180, 11^6 and 19^30. At the two
other active primes each base is a principal unit of exact depth one
(depth three at 2). The neutral factor 105 takes care of 3, 5 and 7.
A final shift in the exponent of 2 enforces 47 ∣ 56*2^k - 1. This prime
is deliberately outside the supports of the initial triple.
-/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

private theorem centerProbe113 (n B : ℕ) (hn : 0<n) :
    ∃ k : ℕ, B≤k ∧ 2^k ≡ 1 [MOD 105^n] ∧ 56*2^k ≡ 1 [MOD 11^n] ∧
      56*2^k+1 ≡ 0 [MOD 19^n] ∧ 56*2^k ≡ 1 [MOD 47] ∧ 2^k ≡ 1 [MOD 3135] := by
  obtain ⟨t,ht,ht23,h105,h11,h19⟩ := pairProbe113 (a:=2^180) (p:=11) (b:=1)
    (q:=19) (l:=1) (c:=56) (w:=0) (d:=1) (v:=1) (r:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) n B hn
  let z := t + 21945^(22*n)*21
  have H (m : ℕ) (hm : m∣21945) (ha : 2^180 ≡ 1 [MOD m]) :
      2^(180*z) ≡ (2^180)^t [MOD m^n] := by
    have h := neutralProbe113 ha (show m^n∣21945^(22*n)*21 from dvd_mul_of_dvd_left
      ((pow_dvd_pow_of_dvd hm n).trans (pow_dvd_pow _ (by omega))) _)
    unfold z
    rw [pow_mul,pow_add]
    simpa only [mul_one] using h.mul_left ((2^180)^t)
  refine ⟨180*z,by unfold z;omega,(H 105 (by decide) (by decide)).trans h105,
    ((H 11 (by decide) (by decide)).mul_left 56).trans (by simpa only [add_zero] using h11),
    (((H 19 (by decide) (by decide)).mul_left 56).add_right 1).trans h19,?_,?_⟩
  case refine_2 =>
    rw [pow_mul]
    simpa only [one_pow] using (show 2^180 ≡ 1 [MOD 3135] by decide).pow z
  have hz : z ≡ 21 [MOD 23] := by
    have h := (show 21945^22 ≡ 1 [MOD 23] by decide).pow n
    rw [←pow_mul,one_pow] at h
    simpa only [one_mul,zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr ht23).add (h.mul_right 21)
  have hz0 : 21≤z := (Nat.le_mul_of_pos_left 21 (show 0<21945^(22*n) by positivity)).trans (Nat.le_add_left _ _)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hz0).mp hz.symm
  have HH := (show (2^180)^23 ≡ 1 [MOD 47] by decide).pow j
  rw [←pow_mul,one_pow] at HH
  rw [pow_mul,show z=23*j+21 by omega,pow_add]
  exact ((HH.mul_right ((2^180)^21)).mul_left 56).trans (by decide)

private theorem glueProbe113 {x y n : ℕ}
    (h2 : x ≡ y [MOD 2^n]) (h105 : x ≡ y [MOD 105^n])
    (h11 : x ≡ y [MOD 11^n]) (h19 : x ≡ y [MOD 19^n]) :
    x ≡ y [MOD 43890^n] := by
  have step {a b : ℕ} (h : a.Coprime b) (ha : x ≡ y [MOD a^n]) (hb : x ≡ y [MOD b^n]) :
      x ≡ y [MOD (a*b)^n] := by
    rw [mul_pow]
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((h.pow_left n).pow_right n)).mp ⟨ha,hb⟩
  exact step (a:=2*105*11) (b:=19) (by decide)
    (step (a:=2*105) (b:=11) (by decide) (step (by decide) h2 h105) h11) h19

theorem powersProbe113 (n B : ℕ) (hn : 0<n) (hB : n≤B) :
    ∃ k e f : ℕ, B≤k ∧ B≤e ∧ B≤f ∧
      55*11^e+1 ≡ 56*2^k [MOD 43890^n] ∧ 57*19^f ≡ 56*2^k+1 [MOD 43890^n] ∧
      56*2^k ≡ 1 [MOD 47] ∧ 2^k ≡ 1 [MOD 3135] := by
  obtain ⟨k,hk,h105,h11,h19,h47,h3135⟩ := centerProbe113 n B hn
  obtain ⟨i,hi,_,hi105,hi2,hi19⟩ := pairProbe113 (a:=11^6) (p:=2) (b:=3)
    (q:=19) (l:=1) (c:=55) (w:=1) (d:=0) (v:=2) (r:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) n B hn
  obtain ⟨j,hj,_,hj105,hj2,hj11⟩ := pairProbe113 (a:=19^30) (p:=2) (b:=3)
    (q:=11) (l:=1) (c:=57) (w:=0) (d:=1) (v:=0) (r:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) n B hn
  have hz := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (hB.trans hk))
  have hz' : 56*2^k ≡ 0 [MOD 2^n] := by simpa only [mul_zero] using hz.mul_left 56
  have hi' := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 11 (by omega : n≤6*i))
  have hj' := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 19 (by omega : n≤30*j))
  rw [pow_mul] at hi' hj'
  refine ⟨k,6*i,30*j,hk,by omega,by omega,?_,?_,h47,h3135⟩
  · rw [pow_mul]
    refine glueProbe113 (hi2.trans hz'.symm)
      (((hi105.mul_left 55).add_right 1).trans (h105.mul_left 56).symm)
      (((hi'.mul_left 55).add_right 1).trans h11.symm) ?_
    apply Nat.ModEq.add_right_cancel' 1
    rw [add_assoc]
    exact hi19.trans h19.symm
  · rw [pow_mul]
    exact glueProbe113 (hj2.trans (hz'.add_right 1).symm)
      ((hj105.mul_left 57).trans ((h105.mul_left 56).add_right 1).symm)
      (hj11.trans (h11.add_right 1).symm) ((hj'.mul_left 57).trans h19.symm)
end Stage113
