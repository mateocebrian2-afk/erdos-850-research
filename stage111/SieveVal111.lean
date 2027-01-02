import ExactVal111

/-! Applied to the six-factor dependence. The base is a divisor of M
and the search box for the exponent has logarithmic length. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2400000

theorem sieveVal111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    ∃ q a : ℕ, 1<q ∧ q∣M ∧ 0<a ∧ a≤L ∧ y/x=q^a ∧
      ∀ w z k Y r : ℕ, 0<w → x+1=3^w*z → ¬3∣z → L<3^k →
      t*Y^2+2 ≡ t [MOD 3^(2*w+k)] → x+1+Y=3^w*r → ¬3∣r →
      (3^(2*w+k)∣(y+1)/(x+1) ↔
        ∀ j : ℕ, j≤L → (2*q^j ≡ t+t*Y [MOD 3^(w+k)] ↔ j=a)) := by
  let M := (t+1)/3
  let L := Nat.log 2 (8*(x+1)^3)
  obtain ⟨hm,hm3,_,_,hkX,_⟩ := large108 hx hxy hs hd ht hred h3 h9 hn
  change t+1=3*M at hm
  obtain ⟨A,C,U,V,m,n,d,ha,_,hu,hv,hdpos,hprod,hu',_,hea,_⟩ :=
    blocksThree109 hx hxy hs hd ht hred h3 hm hm3 hn
  have htX : t≤2*(x+1) := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have ht3 : ¬3∣t := by omega
  have hua : U<A := by
    have huM : U≤M := by rw [hprod];exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 := Nat.mul_le_mul_left t (show 2≤(x+1)*(x+2) by nlinarith)
    rw [←mul_assoc] at h2
    omega
  have hmpos : 0<m := by
    by_contra! h
    rw [show m=0 by omega,pow_zero] at hu'
    have := Nat.one_lt_pow hdpos.ne' hu
    omega
  obtain ⟨q,u,a,hq,hu0,hua',heU,heA⟩ := common109 (by omega) hua hdpos hmpos hu'.symm
  have haL : a≤L := by
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    apply (Nat.pow_le_pow_left (show 2≤q by omega) a).trans
    rw [←heA]
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_right (x+1) htX)
      (show x+2≤2*(x+1) by omega)
    linarith only [hea,hh,show 0<(x+1)^3 by positivity]
  obtain ⟨A',_,_,_,_,hAy,_,heA',_⟩ :=
    rowsSymbol107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  obtain ⟨B,_,hBy,heb,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  refine ⟨q,a,hq,?_,by omega,haL,?_,?_⟩
  · change q∣M
    rw [hprod,heU]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hu0.ne') _
  · rw [hAy,Nat.mul_div_cancel_left _ hx,←heA]
    omega
  intro w z k Y r hw hz hz3 hl hy hr hr3
  rw [hBy,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  have ha' : a<3^k := haL.trans_lt hl
  constructor
  · intro hdiv j hj
    have hj' : j<3^k := hj.trans_lt hl
    constructor
    · intro heq
      exact (exactVal111 ha hw hz hz3 ht3 hea heb heA hy heq hr hr3 ha' hj').mp hdiv
    rintro rfl
    have hc : 2*B+t ≡ t [MOD 3^(2*w+k)] := by
      simpa only [zero_add] using (dvd_mul_of_dvd_right hdiv 2).modEq_zero_nat.add_right t
    have hxy' := centerVal111 ht3 (show t*(x+1)^2+2 ≡ t*Y^2+2 [MOD 3^(2*w+k)]
      by rw [←heb];exact hc.trans hy.symm) hr hr3
    rw [←heA,show 2*A=2*B+t+t*(x+1) by linarith only [hea,heb]]
    exact (hc.of_dvd (pow_dvd_pow 3 (by omega : w+k≤2*w+k))).add (hxy'.mul_left t)
  intro h
  exact (exactVal111 ha hw hz hz3 ht3 hea heb heA hy ((h a haL).mpr rfl) hr hr3 ha' ha').mpr rfl
end Stage111
