import HeightPure106
import CenterFive105

/-! When no multiplicity decreases, a strict sixfold increase is
necessary at the center and at one of the endpoints. -/
namespace Stage106
open Stage95 Stage96 Stage98 Stage105
set_option maxHeartbeats 1600000

private theorem rowPure106 {a b Δ : ℕ} (ha : 0<a) (hd : a∣b) (hu : b∣a^6)
    (hg : a∣Δ) :
    let n := part95 b a 1
    a*n = b ∧ n∣a^5 ∧ n∣(n.gcd Δ)^5 := by
  let n := part95 b a 1
  have he : a*n=b := by
    unfold n part95
    rw [pow_one,Nat.gcd_comm,Nat.gcd_eq_left hd,Nat.mul_div_cancel' hd]
  have hn : n∣a^5 := Nat.dvd_of_mul_dvd_mul_left ha
    (by rw [he,←pow_succ']; exact hu)
  refine ⟨he,hn,?_⟩
  rw [←Nat.pow_gcd_pow]
  exact Nat.dvd_gcd (dvd_pow_self _ (by decide : 5≠0)) (hn.trans (pow_dvd_pow_of_dvd hg 5))

/-- The arithmetic obstruction itself uses no hypothesis on prime supports. -/
theorem sixthPure106 {x y : ℕ} (hx : 6≤x) (hxy : x<y)
    (h0 : x∣y) (hc : x+1∣y+1) (h2 : x+2∣y+2)
    (hu : y∣x^6) (hv : y+2∣(x+2)^6) : False := by
  have hm := massGap95 hxy
  rw [mass95,Nat.gcd_eq_left h0,Nat.gcd_eq_left hc,Nat.gcd_eq_left h2] at hm
  obtain ⟨t,he⟩ := hm
  rw [mul_comm _ t] at he
  have ht : 0<t := Nat.pos_of_mul_pos_right (b:=x*(x+1)*(x+2)) (by omega)
  have he' : 2*y=2*x+t*(x*(x+1)*(x+2)) := by omega
  have ht' : t≤68 := by
    obtain ⟨u,hu'⟩ := hu
    obtain ⟨v,hv'⟩ := hv
    exact heightPure106 hx hxy hc h2 hu' hv' he'
  let n := part95 y x 1
  let m := part95 (y+2) (x+2) 1
  obtain ⟨hn,hn',hn''⟩ := rowPure106 (Δ:=y-x) (by omega) h0 hu (Nat.dvd_sub h0 (dvd_refl x))
  obtain ⟨hm,hm',hm''⟩ := rowPure106 (Δ:=y-x) (by omega) h2 hv
    (by simpa using Nat.dvd_sub h2 (dvd_refl (x+2)))
  have ha : 2+t*(x+1)*(x+2)=2*n := by
    apply Nat.mul_left_cancel (show 0<x by omega)
    change x*n=y at hn
    linarith only [he',hn]
  have hb : 2+t*x*(x+1)=2*m := by
    apply Nat.mul_left_cancel (show 0<x+2 by omega)
    change (x+2)*m=y+2 at hm
    linarith only [he',hm]
  have hg : (n.gcd (y-x))*(m.gcd (y-x))∣2+2*t := by
    simpa only [risePart96,pow_one,Nat.add_zero] using
      (riseCongruences96 (t:=t) (s:=2) (by omega) hxy he).1
  have hh : n*m∣(2+2*t)^5 :=
    (mul_dvd_mul hn'' hm'').trans (by rw [←mul_pow]; exact pow_dvd_pow_of_dvd hg _)
  have hx' : x≤199 := by
    have h1 : t*x^2≤2*n := by rw [←ha]; nlinarith
    have h2' : t*x^2≤2*m := by rw [←hb]; nlinarith
    have hi : t^2*x^4 ≤ 4096*t^5 := by
      calc
        _ = t*x^2*(t*x^2) := by ring
        _ ≤ 2*n*(2*m) := Nat.mul_le_mul h1 h2'
        _ = 4*(n*m) := by ring
        _ ≤ 4*((2+2*t)^5) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hh)
        _ ≤ 4*((4*t)^5) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by ring
    have hj : x^4≤4096*t^3 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<t^2 by positivity)
      linarith only [hi]
    by_contra! h
    have h3 := Nat.pow_le_pow_left h 4
    have h4 := Nat.pow_le_pow_left ht' 3
    norm_num at h3 h4
    omega
  exact lowBothPure106 hx hx' ht ht' (by rw [ha]; exact mul_dvd_mul (dvd_refl _) hn')
    (by rw [hb]; exact mul_dvd_mul (dvd_refl _) hm')

theorem pure106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : ∀ i : ℕ, i≤2 → x+i∣y+i) :
    ¬ y+1∣(x+1)^6 ∧ (¬ y∣x^6 ∨ ¬ y+2∣(x+2)^6) := by
  have hx6 : 6≤x := by
    obtain ⟨p,q,hp,hq,hn,ha,hb⟩ := twoPrimes98 hx hxy hs (by decide : 0≤2)
    have hm := ((Nat.coprime_primes hp hq).mpr hn).mul_dvd_of_dvd_of_dvd ha hb
    have hh : p*q≤x := Nat.le_of_dvd hx hm
    rcases lt_or_gt_of_ne hn <;> nlinarith [hp.two_le,hq.two_le]
  have h0 := hd 0 (by decide)
  have hc := hd 1 (by decide)
  have h2 := hd 2 (by decide)
  constructor
  · exact centerFive105 (k:=1) hx hxy hs h0 h2 (by simpa using hc)
  by_contra! h
  exact sixthPure106 hx6 hxy h0 hc h2 h.1 h.2
end Stage106
