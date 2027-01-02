import LiftSlow113

/-! A quadratic trade-off: in the slow central branch, each reduced endpoint
denominator bounds the opposite common factor and is strictly larger than one. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

private theorem scaleSlow113 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ a : ℕ, a≤2 → same98 (x+a) (y+a)) (hd : y+1∣4*(x+1)^3)
    (hij : i+j=2) (hne : i≠j) :
    ∃ c s k : ℕ, 0<s ∧ s<k ∧ s*(x+1)^3=(y+1)*k ∧
      ((x+i).gcd (y+i)).gcd ((x+j).gcd (y+j))≤c ∧
      3*c*s≤(x+j).gcd (y+j) ∧ c*s≤4 := by
  let B := (x+i).gcd (y+i)
  let G := (x+j).gcd (y+j)
  have hbg1 : B.gcd G∣x+i := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hbg2 : B.gcd G∣x+j := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hbg : B.gcd G∣2 := by
    rcases (show i=0 ∧ j=2 ∨ i=2 ∧ j=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using Nat.dvd_sub hbg2 hbg1
    simpa using Nat.dvd_sub hbg1 hbg2
  obtain ⟨p,q,hp,hq,hpq,hpx,hqx⟩ := twoPrimes98 hx hxy hs (i:=j) (by omega)
  have hPG : p*q∣G := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_gcd hpx ((hs j (by omega) p hp).mp hpx))
    (Nat.dvd_gcd hqx ((hs j (by omega) q hq).mp hqx))
  have hl := Nat.le_of_dvd (show 0<G from Nat.gcd_pos_of_pos_left _ (by omega)) hPG
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hbg' := Nat.le_of_dvd (by decide : 0<2) hbg
  by_cases hd' : y+1∣(x+1)^3
  · obtain ⟨k,hk,hk31,_⟩ := smallCenter111 hx hxy hs hd'
    refine ⟨2,1,k,by decide,by omega,by simpa using hk,hbg',?_,by decide⟩
    apply le_trans _ hl
    rcases lt_or_gt_of_ne hpq with h|h
    · change 2*3≤p*q;exact Nat.mul_le_mul (by omega : 2≤p) (by omega : 3≤q)
    change 3*2≤p*q;exact Nat.mul_le_mul (by omega : 3≤p) (by omega : 2≤q)
  have hx2 : 2∣x+1 := by
    by_contra h2
    have h2y := mt (hs 1 (by decide) 2 Nat.prime_two).mpr h2
    have hc : Nat.Coprime 4 (y+1) := (Nat.prime_two.coprime_iff_not_dvd.mpr h2y).pow_left 2
    exact hd' (hc.symm.dvd_of_dvd_mul_left hd)
  have hi : ¬2∣x+i := by omega
  have hj : ¬2∣x+j := by omega
  have hh : B.gcd G≠2 := by intro h;rw [h] at hbg1;exact hi hbg1
  obtain ⟨k,hk124,hk,_⟩ := slowThree112 hx hxy hs hd
  refine ⟨1,4,k,by decide,by omega,hk,(show B.gcd G≤1 by omega),?_,by decide⟩
  apply le_trans _ hl
  have hp3 : p≠2 := by rintro rfl;exact hj hpx
  have hq3 : q≠2 := by rintro rfl;exact hj hqx
  rcases lt_or_gt_of_ne hpq with h|h
  · exact Nat.mul_le_mul (by omega : 3≤p) (by omega : 4≤q)
  change 4*3≤p*q;exact Nat.mul_le_mul (by omega : 4≤p) (by omega : 3≤q)

theorem endpointsSlow113 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ a : ℕ, a≤2 → same98 (x+a) (y+a)) (hd : y+1∣4*(x+1)^3)
    (hij : i+j=2) (hne : i≠j) :
    ¬x+i∣y+i ∧
    (x+j).gcd (y+j)<12*(part95 (x+i) (y+i) 1)^2 ∧
    (x+i)*(x+j).gcd (y+j)<8*(part95 (x+i) (y+i) 1)^2*(x+1) := by
  obtain ⟨c,s,k,hsp,hks,ek,hbg,hgl,hcs⟩ := scaleSlow113 hx hxy hs hd hij hne
  let B := (x+i).gcd (y+i)
  let G := (x+j).gcd (y+j)
  let A := part95 (x+i) (y+i) 1
  let T := (x*(x+2)).gcd (y-x)
  have ht : 0<T := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hh (a : ℕ) (ha : a=0 ∨ a=2) : (x+a).gcd (y+a)∣T := by
    apply Nat.dvd_gcd
    · rcases ha with rfl|rfl
      · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    rw [show y-x=y+a-(x+a) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hb : B∣T := hh i (by omega)
  have hg : G∣T := hh j (by omega)
  have he : x+i=A*B := by
    unfold A B part95
    rw [pow_one,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hu : T<2*s*A*(x+1) := liftSlow113 hx hxy hsp hks ek (by omega) he
    (hb.trans (Nat.gcd_dvd_right _ _))
  have hprod : B*G≤c*T := by
    rw [←Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul hbg (Nat.le_of_dvd ht (Nat.lcm_dvd hb hg))
  have ha : 0<A := partPos95 (by omega) _ _
  have hc : 0<c := Nat.pos_of_mul_pos_right (b:=T) (by
    have h : 0<B*G := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.gcd_pos_of_pos_left _ (by omega))
    exact h.trans_le hprod)
  have hq : (x+i)*G<2*(c*s)*A^2*(x+1) := by
    calc
      _ = A*(B*G) := by rw [he];ring
      _ ≤ A*(c*T) := Nat.mul_le_mul_left _ hprod
      _ < A*(c*(2*s*A*(x+1))) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hu hc) ha
      _ = _ := by ring
  have hx2 : 2≤x := by
    obtain ⟨p,_,hp,_,_,hp',_⟩ := twoPrimes98 hx hxy hs (i:=0) (by decide)
    exact hp.two_le.trans (Nat.le_of_dvd hx hp')
  have hl : G<3*c*s*A^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x+i)
    linarith only [hq,Nat.mul_le_mul_left (c*s*A^2) (show 2*(x+1)≤3*(x+i) by omega)]
  refine ⟨?_,lt_of_lt_of_le hl (Nat.mul_le_mul_right _ (by linarith only [hcs] : 3*c*s≤12)),?_⟩
  · intro hm
    have h1 : A=1 := by
      unfold A part95
      rw [pow_one,Nat.gcd_eq_left hm,Nat.div_self (by omega)]
    rw [h1,one_pow,mul_one] at hl
    exact (Nat.not_lt_of_ge hgl) hl
  exact lt_of_lt_of_le hq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end Stage113
