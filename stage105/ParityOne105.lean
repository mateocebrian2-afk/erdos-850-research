import All104
import CenterFive105
import RightLoss103

namespace Stage105
open Stage95 Stage96 Stage98 Stage99 Stage103 Stage104
set_option maxHeartbeats 1500000

private theorem coeffParityOne105 {M a b : ℕ} (hm : 4≤M) (ha : 1≤a) (hb : 2≤b)
    (he : a*b*M+b+3*M=M^2+3+a) : M=a*b+3 := by
  have hb' : b<M := by
    by_contra! h
    have hl := Nat.mul_le_mul_right M (Nat.mul_le_mul_left a h)
    have h2 := Nat.mul_le_mul_right (M*M-1) ha
    have hh : 1≤M*M := by nlinarith
    have h3 := Nat.sub_add_cancel hh
    have h4 := congrArg (a * ·) h3
    dsimp only at h4
    nlinarith
  have ha' : a+3<M := by
    by_contra! h
    have hl := Nat.mul_le_mul_right M (Nat.mul_le_mul_left a hb)
    have h1 := Nat.mul_le_mul_right (2*M-1) (show M≤a+3 by omega)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at h1
    have h2 := Nat.mul_le_mul (show M≤a+3 by omega) (show 1≤2*M by omega)
    nlinarith [Nat.mul_le_mul_right M hm]
  have h : b ≡ 3+a [MOD M] := by
    calc
      _ ≡ a*b*M+b+3*M [MOD M] := by
        simpa using (((dvd_mul_left M (a*b)).modEq_zero_nat.add_right b).add
          (dvd_mul_left M 3).modEq_zero_nat).symm
      _ = M^2+3+a := he
      _ ≡ 3+a [MOD M] := by
        simpa using (((dvd_pow_self M (by decide : 2≠0)).modEq_zero_nat.add_right 3).add_right a)
  have heq : b=3+a := by
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hb',Nat.mod_eq_of_lt (by omega : 3+a<M)] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0<M by omega)
  nlinarith only [he,heq]

private theorem rightEndpointParity105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : x+2∣y+2)
    (hc : x+1∣y+1) (hu : y+1∣(x+1)^4) : False := by
  obtain ⟨p,q,hp,hq,hne,hpx,hqx⟩ := twoPrimes98 hx hxy hs (by decide : 0≤2)
  have hm : 4≤x+2 := by have := Nat.le_of_dvd hx hpx; have := hp.two_le; omega
  obtain ⟨U,hU⟩ := hc
  obtain ⟨V,hV⟩ := hu
  have he : U*V=(x+1)^3 := by
    apply Nat.mul_left_cancel (show 0<x+1 by omega)
    rw [←mul_assoc,←hU,←hV]
    ring
  have h1 : 1<U := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (x+1) h]
  have hr : x+2∣U-1 := by
    have h : x+2∣U*(x+2) := dvd_mul_left _ _
    have ht := Nat.dvd_sub h hd
    rwa [show U*(x+2)-(y+2)=U-1 by
      have : U*(x+2)=y+1+U := by rw [hU]; ring
      omega] at ht
  obtain ⟨a,ha⟩ := hr
  have ha0 : 1≤a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
  have hU' : U=a*(x+2)+1 := by rw [mul_comm] at ha; omega

  have hsV : x+2∣V+1 := by
    have h : x+2∣U*V+1 := by rw [he]; exact ⟨x^2+x+1,by ring⟩
    rw [hU',show (a*(x+2)+1)*V+1=(x+2)*(a*V)+(V+1) by ring] at h
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
  obtain ⟨b,hb⟩ := hsV
  have hb0 : 2≤b := by
    by_contra! h
    interval_cases b
    · rw [mul_zero] at hb; omega
    rw [mul_one] at hb
    have hv : V=x+1 := by omega
    rw [hv] at hV
    have hh : (x+1)^3=y+1 := Nat.mul_right_cancel (show 0<x+1 by omega)
      (by rw [←pow_succ]; exact hV)
    exact rankTwo98 hx hxy hs (by decide : 1≤2) (by decide : 0<3) (by decide : 0<1)
      (by simpa)
  have he' : a*b*(x+2)+b+3*(x+2)=(x+2)^2+3+a := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<x+2 by omega)
    have h : (a*(x+2)+1)*((x+2)*b)=(x+1)^3+(a*(x+2)+1) := by
      rw [←hU',←hb,mul_add,he,mul_one]
    linarith only [h]
  have hM := coeffParityOne105 hm ha0 hb0 he'
  have aux {r : ℕ} (hr : r.Prime) (hrx : r∣x) : r=2 := by
    have hry : r∣y := (hs 0 (by decide) r hr).mp hrx
    have ht := Nat.dvd_sub hry hrx
    have hΔ : y-x=(x+1)*a*(x+2) := by
      have h : y=x+(x+1)*a*(x+2) := by rw [hU'] at hU; linarith only [hU]
      omega
    rw [hΔ] at ht
    rcases hr.dvd_mul.mp ht with h|h
    · rcases hr.dvd_mul.mp h with h|h
      · exact (hr.not_dvd_one ((Nat.dvd_add_right hrx).mp h)).elim
      have hs' : x=a*b+1 := by omega
      rw [hs'] at hrx
      exact (hr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h b)).mp hrx)).elim
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((Nat.dvd_add_right hrx).mp h)
  exact hne ((aux hp hpx).trans (aux hq hqx).symm)

/-- If either endpoint does not lose multiplicity, the center cannot
have all its ratios in [1,4]. No upper bound at either endpoint is needed. -/
theorem endpointCenterFour105 {x y j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hj : j=0 ∨ j=2)
    (hd : x+j∣y+j) (hc : x+1∣y+1) (hu : y+1∣(x+1)^4) : False := by
  rcases hj with rfl|rfl
  · have H := ((centerLoss103 (n:=1) hx hxy hs (by decide : 0<1)
      (by rw [pow_one,pow_one]; exact hc)).2 (by rw [pow_one]; exact hu)).1
    have hh : x∣y := hd
    rw [loss103,Nat.gcd_eq_left hh,Nat.div_self hx] at H
    exact lt_irrefl _ H
  exact rightEndpointParity105 hx hxy hs hd hc hu

end Stage105
