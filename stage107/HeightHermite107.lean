import SquareHermite107

/-! A uniform sixth power height bound from the second-order quotient. -/
namespace Stage107
open Stage95 Stage96 Stage98 Stage106
set_option maxHeartbeats 2300000

private theorem minHermite107 {X Y n r : ℕ} (hX : 8∣X) (hx : 8≤X)
    (hs : ∀ p : ℕ, p.Prime → p∣Y → p∣X)
    (hn : Y=X^2*n) (hr : 0<r)
    (he : 2*Y+3*X^5=r*(X^3-X)^2+5*X^3) :
    2∣r ∧ 6≤r ∧ ∀ p : ℕ, p.Prime → p∣n → p∣r := by
  obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le (show 1≤X^2 by nlinarith)
  have he' : 2*n+3*X^3=r*K^2+5*X := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<X^2 by positivity)
    have h : X^3-X=X*K := by
      apply Nat.sub_eq_of_eq_add
      linarith only [congrArg (X* ·) hK]
    rw [h,hn] at he
    linarith only [he]
  have hdiv {d : ℕ} (hd : d∣X) : 2*n ≡ r [MOD d] := by
    have hc : d∣3*X^3 := dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide : 3≠0))) _
    have hl := (hd.trans (dvd_pow_self _ (by decide : 2≠0))).modEq_zero_nat
    rw [hK] at hl
    have hk : K^2 ≡ 1 [MOD d] := by
      have h := (hl.mul_right K).add_right 1
      rw [add_mul,one_mul,zero_mul,zero_add] at h
      rw [pow_two]
      exact Nat.ModEq.add_left_cancel' (1+K) (by
        rw [show 1+K+K*K=K+K*K+1 by ring]
        simpa using h.trans (hl.add_right 1).symm)
    have h' := hc.modEq_zero_nat.add_left (2*n)
    rw [he',add_zero] at h'
    exact h'.symm.trans (by simpa using
      ((hk.mul_left r).add (dvd_mul_of_dvd_right hd 5).modEq_zero_nat))
  have hs' (p : ℕ) (hp : p.Prime) (hd : p∣n) : p∣r := by
    have hpx := hs p hp (by rw [hn]; exact dvd_mul_of_dvd_right hd _)
    exact ((hdiv hpx).dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right hd _)
  have h8 : 2*n%8=r%8 := hdiv hX
  refine ⟨by omega,?_,hs'⟩
  have hbig : 2<n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2)
    have hk : 6*X≤K := by nlinarith
    have hh' : 3*X^3+4<K^2 := by
      nlinarith only [hK,Nat.mul_le_mul_right K hk,congrArg (X * ·) hK,hx,
        Nat.mul_le_mul_left X hx,Nat.mul_le_mul_left (X^2) hx]
    nlinarith only [he',hh',Nat.mul_le_mul_right (K^2) hr,hx]
  by_contra! h
  have haux (m : ℕ) (hm : 1<m) (hmd : m∣n) : 2∣m := by
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hm.ne'
    have hpr := hs' p hp (hpd.trans hmd)
    have hp4 : p∣4 := by
      rcases (show r=2 ∨ r=4 by omega) with ha|ha
      · rw [ha] at hpr; exact hpr.trans (by decide)
      rwa [ha] at hpr
    have hp2 := hp.dvd_of_dvd_pow (show p∣2^2 from hp4)
    rwa [←(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2]
  have hn' := haux n (by omega) (dvd_refl n)
  have hn'' := haux (n/2) (by omega) (Nat.div_dvd_of_dvd hn')
  omega


private theorem bigHermite107 {X Y r : ℕ} (hx : 8≤X) (hr : 6≤r)
    (he : 2*Y+3*X^5=r*(X^3-X)^2+5*X^3) :
    (X+1)^6<Y := by
  have hh : X^3-X+X=X^3 := Nat.sub_add_cancel (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<X) (by decide : 1≤3))
  have hs : (X^3-X)^2+2*X^4=X^6+X^2 := by
    linarith only [congrArg (·^2) hh,congrArg (·*X) hh]
  have hb : 2*(X+1)^6+3*X^5 < 6*(X^3-X)^2+5*X^3 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
    linarith only [hs,show 0≤k by omega,show 0≤k^2 by positivity,
      show 0≤k^3 by positivity,show 0≤k^4 by positivity,show 0≤k^5 by positivity,
      show 0≤k^6 by positivity]
  linarith only [hb,he,Nat.mul_le_mul_right ((X^3-X)^2) hr]

theorem squareHermite107 {x y : ℕ} (hx : 0<x)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h0 : x^2∣y) (hc : (x+1)^2∣y+1) (h2 : (x+2)^2∣y+2) :
    8∣x+1 ∧ (x+2)^6<y+1 ∧
    ∃ r : ℕ, 2∣r ∧ 6≤r ∧
      2*(y+1)+3*(x+1)^5=r*(block95 x)^2+5*(x+1)^3 ∧
      (∀ p : ℕ, p.Prime → p∣(y/x^2) → (p:ℤ)∣4*(r:ℤ)-15) ∧
      (∀ p : ℕ, p.Prime → p∣((y+1)/(x+1)^2) → p∣r) ∧
      (∀ p : ℕ, p.Prime → p∣((y+2)/(x+2)^2) → p∣4*r+15) := by
  obtain ⟨ho,r,hr,he⟩ := integralHermite107 hx h0 hc h2
  have h8 : 8∣x+1 := by
    rw [Nat.odd_iff] at ho
    have hh := residues96 hs
    have h4 := (pow_dvd_pow_of_dvd (by omega : 2∣x+1) 2).trans hc
    have h16 := (pow_dvd_pow_of_dvd (by omega : 4∣x+1) 2).trans hc
    omega
  have hx8 : 8≤x+1 := Nat.le_of_dvd (by omega) h8
  have hh : (x+1)^3-(x+1) = block95 x := by
    apply Nat.sub_eq_of_eq_add
    unfold block95
    ring
  have he' := he
  rw [←hh] at he'
  have hn := (Nat.mul_div_cancel' hc).symm
  obtain ⟨hre,hr6,hrc⟩ := minHermite107 h8 hx8
    (fun p hp => (hs 1 (by decide) p hp).mpr) hn hr he'
  refine ⟨h8,bigHermite107 hx8 hr6 he',r,hre,hr6,he,?_,hrc,?_⟩
  · intro p hp hpd
    have hv := (hs 0 (by decide) p hp).mpr (hpd.trans (Nat.div_dvd_of_dvd h0))
    have ht : p.Coprime 2 := (Nat.coprime_two_right.mpr ho).of_dvd_left hv
    have h := (localHermite107 (i:=0) (r:=r) hx (by decide) (Nat.coprime_one_right r)
      (by simpa using he) hv ht).mp (by simpa [part95,Nat.gcd_comm y,Nat.gcd_eq_left h0] using hpd)
    simpa [coefficientHermite107] using h
  intro p hp hpd
  have hv := (hs 2 (by decide) p hp).mpr (hpd.trans (Nat.div_dvd_of_dvd h2))
  have ht : p.Coprime 2 := (Nat.coprime_two_right.mpr (by rw [Nat.odd_iff];omega : Odd (x+2))).of_dvd_left hv
  have h := (localHermite107 (i:=2) (r:=r) hx (by decide) (Nat.coprime_one_right r)
    (by simpa using he) hv ht).mp (by simpa [part95,Nat.gcd_comm (y+2),Nat.gcd_eq_left h2] using hpd)
  exact_mod_cast (show (p:ℤ)∣4*(r:ℤ)+15 by simpa [coefficientHermite107] using h)
end Stage107
