import BootstrapThree108

/-! A restriction on exponents of a relation truncated at the prime 3. -/
namespace Stage108
set_option maxHeartbeats 1500000

private theorem linThree108 {A X G : ℕ} (h : A ≡ 1+X [MOD G^2]) (hx : G∣X) (k : ℕ) :
    A^k ≡ 1+k*X [MOD G^2] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [pow_succ]
    refine (ih.mul h).trans ?_
    rw [show (1+k*X)*(1+X)=1+(k+1)*X+k*X^2 by ring]
    simpa only [add_zero] using ((dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) k).modEq_zero_nat.add_left (1+(k+1)*X))

private theorem fixedThree108 {G M : ℕ} (hh : 3*M ≡ 3 [MOD G^2]) (d : ℕ) :
    3*M^d ≡ 3 [MOD G^2] := by
  induction d with
  | zero => rw [pow_zero,mul_one]
  | succ d ih =>
    rw [pow_succ M,←mul_assoc]
    exact (ih.mul_right M).trans hh

theorem exponentThree108 {A C X B M T G m n d : ℕ} (hx : G∣X) (hb : G^2∣B)
    (ht : T+1=3*M) (he : 2*B+T=T*X^2+2)
    (ha : A*X+1=X*B+A) (hc : C*X+C=X*B+1)
    (hr : A^m*C^n=M^d) :
    3*m*X ≡ 3*n*X [MOD G^2] := by
  have hx2 := pow_dvd_pow_of_dvd hx 2
  have hm : 3*M ≡ 3 [MOD G^2] := by
    have hh := ((dvd_mul_of_dvd_right hb 2).modEq_zero_nat.add_right (3*M)).symm
    rw [zero_add,show 2*B+3*M=T*X^2+3 by omega] at hh
    exact hh.trans (by simpa only [zero_add] using ((dvd_mul_of_dvd_right hx2 T).modEq_zero_nat.add_right 3))
  have hs : X*B ≡ 0 [MOD G^2] := (dvd_mul_of_dvd_right hb X).modEq_zero_nat
  have ham : A*X+1 ≡ A [MOD G^2] := by
    rw [ha]
    simpa only [zero_add] using hs.add_right A
  have hcm : C*X+C ≡ 1 [MOD G^2] := by
    rw [hc]
    simpa only [zero_add] using hs.add_right 1
  have hax : A*X ≡ X [MOD G^2] := by
    have hh := (ham.symm.mul_right X)
    rw [show (A*X+1)*X=A*X^2+X by ring] at hh
    exact hh.trans (by simpa only [zero_add] using ((dvd_mul_of_dvd_right hx2 A).modEq_zero_nat.add_right X))
  have hot : A ≡ 1+X [MOD G^2] := ham.symm.trans (by rw [add_comm 1];exact hax.add_right 1)
  have hac : A*C ≡ 1 [MOD G^2] := by
    refine (hot.mul_right C).trans ?_
    rw [show (1+X)*C=C*X+C by ring]
    exact hcm
  have hh : 3*A^m ≡ 3*A^n [MOD G^2] := by
    have hv := (hac.pow n).mul_left (3*A^m)
    rw [one_pow,mul_one,show 3*A^m*(A*C)^n=3*(A^m*C^n)*A^n by rw [mul_pow];ring,hr] at hv
    exact hv.symm.trans ((fixedThree108 hm d).mul_right _)
  have hn := ((linThree108 hot hx m).symm.mul_left 3).trans
    (hh.trans ((linThree108 hot hx n).mul_left 3))
  rw [mul_add,mul_add,mul_one,←mul_assoc 3 m,←mul_assoc 3 n] at hn
  exact Nat.ModEq.add_left_cancel' _ hn

theorem cancelThree108 {X G Q m n : ℕ} (hg : 0<G) (hx : X=G*Q) (hcop : G.Coprime Q)
    (h : 3*m*X ≡ 3*n*X [MOD G^2]) :
    3*m ≡ 3*n [MOD G] := by
  rw [hx,pow_two,show 3*m*(G*Q)=G*(3*m*Q) by ring,show 3*n*(G*Q)=G*(3*n*Q) by ring] at h
  exact Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one (Nat.ModEq.mul_left_cancel' hg.ne' h)


theorem centralExponentThree108 {A C X B M T p m n d : ℕ}
    (hx : 0<X) (hb : 0<B) (hp : p.Prime)
    (hv : 2*X.factorization p ≤ B.factorization p)
    (ht : T+1=3*M) (he : 2*B+T=T*X^2+2)
    (ha : A*X+1=X*B+A) (hc : C*X+C=X*B+1)
    (hr : A^m*C^n=M^d) :
    3*m ≡ 3*n [MOD p^(X.factorization p)] := by
  let k := X.factorization p
  have hh : p^k∣X := (hp.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl
  obtain ⟨Q,hQ⟩ := hh
  have hn : ¬p∣Q := by
    intro hd
    have hu : p^(k+1)∣X := by rw [hQ,pow_succ];exact mul_dvd_mul_left _ hd
    have hle : k+1≤k := (hp.pow_dvd_iff_le_factorization hx.ne').mp hu
    omega
  have hu : (p^k)^2∣B := by
    rw [←pow_mul,mul_comm k]
    exact (hp.pow_dvd_iff_le_factorization hb.ne').mpr hv
  exact cancelThree108 (pow_pos hp.pos k) hQ ((hp.coprime_iff_not_dvd.mpr hn).pow_left k)
    (exponentThree108 (show p^k∣X from ⟨Q,hQ⟩) hu ht he ha hc hr)

end Stage108
