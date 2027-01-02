import CenterFour104

/-! A pair of coefficients for complementary factors of a fifth power.
The remaining integer calculation is independent of the two starts. -/
namespace Stage105
set_option maxHeartbeats 3200000

private theorem finiteFive105 (j u p : ℕ) (hj : 0<j) (hu : 0<u)
    (hb : j*u<8) (hp : 1<p) (hmax : p<64)
    (he : j*u*p^2 + 2*j*p + 8*u*p = 8*p^2 + 2*u^2 + j*u) : False := by
  have h : ∀ a b : Fin 8, 0<a.val → 0<b.val → a.val*b.val<8 →
      ∀ P : Fin 64, 1<P.val →
      a.val*b.val*P.val^2 + 2*a.val*P.val + 8*b.val*P.val ≠
         8*P.val^2+2*b.val^2+a.val*b.val := by decide
  exact h ⟨j,by have := Nat.le_mul_of_pos_right j hu; omega⟩
    ⟨u,by have := Nat.le_mul_of_pos_left u hj; omega⟩ hj hu hb ⟨p,hmax⟩ hp he

private theorem checkFive105 {P j u : ℕ} (hp : 1<P) (hj : 0<j) (hu : 0<u)
    (hlt : u<2*P)
    (he : j*u*P^2 + 2*j*P + 8*u*P = 8*P^2 + 2*u^2 + j*u) : False := by
  have hb : j*u<8 := by
    have hu' := Nat.mul_lt_mul_of_pos_left hlt hj
    have hv := Nat.mul_lt_mul_of_pos_right hlt hu
    apply Nat.lt_of_mul_lt_mul_right (a:=P^2)
    nlinarith only [he,hu',hv, show 0<u*P by positivity]
  have hmax : P<64 := by
    have hj' : j≤7 := by have := Nat.le_mul_of_pos_right j hu; omega
    have hu' : u≤7 := by have := Nat.le_mul_of_pos_left u hj; omega
    have hb' := Nat.mul_le_mul_right (P^2) (show j*u≤7 by omega)
    have hsum : j+u≤8 := by nlinarith
    have hlt' := Nat.mul_le_mul_right P (show 2*j+8*u≤63 by omega)
    nlinarith [show 0<j*u by positivity]
  exact finiteFive105 j u P hj hu hb hp hmax he


theorem coeffFive105 {P a b : ℕ} (hp : 1<P) (ha : 3≤a) (hb : 0<b)
    (he : a*b*P^2 + 2*P*a + 2*b = 4*P*(P^2+1)+a*b) : False := by
  have ht : a*b<4*P := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (P^2-1) h
    have hP : 0<P^2 := by positivity
    have hv : 4*P*P^2+a*b ≤ a*b*P^2+4*P := by
      rw [Nat.mul_sub,Nat.mul_sub] at hh
      have h1 := Nat.le_mul_of_pos_right (4*P) hP
      have h2 := Nat.le_mul_of_pos_right (a*b) hP
      rw [mul_one,mul_one] at hh
      omega
    have hl : P*a+b≤4*P := by nlinarith only [he,hv]
    have ha' : a=3 := by
      have ha4 : a<4 := Nat.lt_of_mul_lt_mul_left (a:=P) (by nlinarith only [hl,hb])
      omega
    rw [ha'] at h hl
    omega
  have hlt : b<2*P := by have := Nat.mul_le_mul_right b ha; omega
  let j := 4*P-a*b
  have hj : 0<j := Nat.sub_pos_of_lt ht
  have he' : j+a*b = 4*P := Nat.sub_add_cancel ht.le
  apply checkFive105 hp hj hb hlt
  have he'' : j*P^2 + 8*P = 2*P*a + 2*b + j := by
    nlinarith only [he,he',congrArg (· * P^2) he']
  nlinarith only [congrArg (· * b) he'',congrArg (·* (2*P)) he']

/-- If U is congruent to 1 and V to P modulo a common divisor M of
P²−1 with index at most two, UV=P⁵ forces a trivial factor. -/
theorem factorsFive105 {P M U V : ℕ} (hp : 1<P) (hm : P^2-1 ∣ 2*M)
    (hu : 1<U) (hv : 1<V) (hne : U≠P^2) (hne' : V≠P)
    (hprod : U*V=P^5) (hh : U ≡ 1 [MOD M]) (hk : V ≡ P [MOD M]) : False := by
  have hp2 := Nat.pow_le_pow_left (show 2≤P by omega) 2
  have hPV : P<V := by
    by_contra! h
    have hd := (Nat.modEq_iff_dvd' h).mp hk
    have ht := Nat.le_of_dvd (show 0<2*(P-V) by omega)
      (hm.trans (mul_dvd_mul (dvd_refl 2) hd))
    have hsq : 2*P≤P^2 := by nlinarith
    omega
  obtain ⟨a,ha⟩ := hm.trans (mul_dvd_mul (dvd_refl 2)
    ((Nat.modEq_iff_dvd' hu.le).mp hh.symm))
  obtain ⟨b,hb⟩ := hm.trans (mul_dvd_mul (dvd_refl 2)
    ((Nat.modEq_iff_dvd' hPV.le).mp hk.symm))
  have hb' : 0<b := by
    by_contra! h
    rw [show b=0 by omega,mul_zero] at hb
    omega
  have ha' : 3≤a := by
    by_contra! h
    interval_cases a
    · rw [mul_zero] at ha
      omega
    · rw [mul_one] at ha
      obtain ⟨p,hp',hpu⟩ := Nat.exists_prime_and_dvd (show U≠1 by omega)
      have hd : p∣P := hp'.dvd_of_dvd_pow (show p∣P^5 by rw [←hprod]; exact dvd_mul_of_dvd_left hpu _)
      have hv : p∣P^2+1 := by rw [show P^2+1=2*U by omega]; exact dvd_mul_of_dvd_right hpu _
      exact hp'.not_dvd_one ((Nat.dvd_add_right (hd.trans (dvd_pow_self _ (by decide)))).mp hv)
    omega
  let T := P^2-1
  have ht : T+1=P^2 := by unfold T; omega
  have hu' : 2*U=T*a+2 := by unfold T; omega
  have hv' : 2*V=T*b+2*P := by unfold T; omega
  have hh' : a*b*T + 2*P*a+2*b=4*P*(P^2+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<T by omega)
    apply Nat.add_right_cancel (m:=4*P)
    calc
      _ = (T*a+2)*(T*b+2*P) := by ring
      _ = 4*P^5 := by rw [←hu',←hv',←hprod]; ring
      _ = T*(4*P*(P^2+1))+4*P := by
        rw [show P^5=P*(P^2)^2 by ring,←ht]
        ring
  apply coeffFive105 hp ha' hb'
  nlinarith only [hh',congrArg (fun z => a*b*z) ht]

end Stage105
