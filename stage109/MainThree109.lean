import BlocksThree109
import BoundThree109

/-! If all central prime divisors occur in K, the exponent of M modulo X
can be shortened using a single valuation at each endpoint. Together with
the fifth-order certificate this gives a finite range for M and X. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2600000

private theorem unitThree109 {A X t z : ℕ} (h : 2*A=2+t*X*z)
    (h2 : 2∣t*z) : 1 ≡ A [MOD X] := by
  obtain ⟨k,hk⟩ := h2
  rw [mul_right_comm t X z,hk] at h
  rw [show A=1+X*k by linarith only [h]]
  simpa only [add_zero] using (dvd_mul_right X k).zero_modEq_nat.add_left 1

private theorem sizeThree109 {A X t z : ℕ} (hx : 0<X) (ht : t≤2*X) (hz : z≤2*X)
    (h : 2*A=2+t*X*z) : A≤8*X^3 := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_right X ht) hz
  linarith only [h,hh,show 0<X^3 by positivity]

theorem finiteThree109 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hk : ∀ p : ℕ, p.Prime → p∣x+1 → p∣K) :
    let M := (t+1)/3
    10≤M ∧ M<3538 ∧ M%3=1 ∧ x+1<102000000 ∧
    (∀ p : ℕ, p.Prime → p∣x+1 → p∣M-1) ∧
    3*(x*(x+2)) ≡ 12*M+40*M^2 [MOD M^3] ∧
    ∃ a c : ℕ, 0<a ∧ 0<c ∧ a<120 ∧ c<120 ∧ x+1∣(M-1)*(2*(a*c)) := by
  let M := (t+1)/3
  obtain ⟨hm,hm3,h10,hz,hkX,_,_,_,hf,_⟩ := large108 hx hxy hs hd ht hred h3 h9 hn
  change t+1=3*M at hm
  change 10≤M at h10
  have hm1 : 1<M := by omega
  have htX : t≤2*(x+1) := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have h4 (h : 2∣x+1) : 4∣M-1 := by
    have := hk 2 Nat.prime_two h
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hsup (p : ℕ) (hp : p.Prime) (h : p∣x+1) : p∣M-1 := by
    have hpk := hk p hp h
    by_cases h3p : p=3
    · subst p
      change M%3=1 at hm3
      omega
    apply (hp.dvd_mul.mp (show p∣3*(M-1) from ?_)).resolve_left
      (fun he => h3p ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp he))
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩
    · rw [show 3*(M-1)=2*K by omega];exact dvd_mul_of_dvd_right hpk 2
    rw [show 3*(M-1)=K by omega];exact hpk
  obtain ⟨A,C,U,V,m,n,d,ha,hc,_,_,hdpos,hprod,hu,hv,hea,hec⟩ :=
    blocksThree109 hx hxy hs hd ht hred h3 hm hm3 hn
  obtain ⟨a,u,hap,hal,hau⟩ := shortThree109 ha hdpos hu
  obtain ⟨c,v,hcp,hcl,hcv⟩ := shortThree109 hc hdpos hv
  have h2 : 2∣t ∨ 2∣x := by
    by_cases h : 2∣x+1
    · specialize h4 h
      omega
    omega
  have hA := unitThree109 hea (h2.elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right (by omega) _))
  have hC := unitThree109 hec (h2.elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right h _))
  have hmod : 1 ≡ M^(a*c) [MOD x+1] := by
    rw [hprod,mul_pow,pow_mul,hau,mul_comm a c,pow_mul V,hcv]
    simpa only [one_pow,one_mul] using (((hA.pow u).pow c).mul ((hC.pow v).pow a))
  have hdiv := liftThree109 (show 0<x+1 by omega) hm1 (show 0<a*c by positivity)
    hsup h4 ((Nat.modEq_iff_dvd' (Nat.one_lt_pow (by positivity : a*c≠0) hm1).le).mp hmod)
  have hmax : x+1≤2*M*(max a c)^2 := by
    have hmpos : 0<M-1 := by omega
    apply (Nat.le_of_dvd (by positivity) hdiv).trans
    rw [pow_two,show 2*M*(max a c*max a c)=M*(2*(max a c*max a c)) by ring]
    exact Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)))
  have hb : 2^(max a c)≤8*(x+1)^3 := by
    rcases max_choice a c with h|h
    · rw [h]
      exact hal.trans (sizeThree109 (by omega) htX (by omega) hea)
    rw [h]
    exact hcl.trans (sizeThree109 (by omega) htX (by omega) hec)
  obtain ⟨he,hM,hX⟩ := boundThree109 (by omega : 0<max a c) hmax hb (by
    intro hl
    have hh := (hf hl).2
    change M^5<27*(x*(x+2)) at hh
    linarith only [hh])
  refine ⟨h10,hM,hm3,hX,hsup,?_,a,c,hap,hcp,by omega,by omega,hdiv⟩
  have hpow := (bridge108 hx hxy hs hd ht hred h3 hm hm3 hn).2.2.1
  obtain ⟨A',C',_,_,_,hyA,hyC,ha',hc',_⟩ :=
    rowsSymbol107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [show y/x=A' by rw [hyA,Nat.mul_div_cancel_left _ hx],
      show (y+2)/(x+2)=C' by rw [hyC,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]] at hpow
  rw [show t=3*M-1 by omega] at ha' hc'
  rw [mul_right_comm] at hc'
  exact residueThree108 hm1.le hm3 hz (equationThree108 hm1.le ha' hc') hpow

end Stage109
