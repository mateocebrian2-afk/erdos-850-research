import ExceptionFree109

/-! A comparison of missing factors at the center and at the two endpoints.
The polynomial division works with any positive U such that E divides U H. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

theorem scaled109 {D R Z U d H : ℕ} (hD : 0<D) (hr : 0<R) (hz : 0<Z) (hu : 0<U) (hd : 0<d)
    (hh : H+1=(R*Z)^2) (he : d*Z+3*D∣U*H) (hb : 9*D^2*R^2*U≤Z) (hc : 6*D*R^2*U^2≤Z) : d=3*D*R := by
  let E := d*Z+3*D
  have he0 : 0<E := by unfold E;omega
  have h1 : E∣U*(3*D*R^2*Z+d) := by
    apply (Nat.dvd_add_left (show E∣d*(U*H) from dvd_mul_of_dvd_right he _)).mp
    have hid : U*(3*D*R^2*Z+d)+d*(U*H)=E*(U*R^2*Z) := by
      unfold E
      linarith only [congrArg (fun z => d*U*z) hh]
    rw [hid]
    exact dvd_mul_right _ _
  have hle := Nat.le_of_dvd (by positivity) h1
  have hRU : U≤D^2*R^2*U := Nat.le_mul_of_pos_left _ (by positivity)
  have h2u : 2*U≤Z := by linarith only [hb,hRU,hu]
  have hd6 : d<6*D*R^2*U := by
    by_contra! h
    unfold E at hle
    linarith only [hle,Nat.mul_le_mul_right Z h,Nat.mul_le_mul_left d h2u,hD]
  have hsmall : U*(3*D*R)^2 < E := by
    unfold E
    linarith only [hb,Nat.mul_le_mul_right Z hd,hD]
  have hbig : U*d^2 < E := by
    unfold E
    linarith only [Nat.mul_le_mul_left (U*d) hd6.le, Nat.mul_le_mul_left d hc,hD]
  have eq : U*d^2 ≡ U*(3*D*R)^2 [MOD E] := by
    have h := (h1.modEq_zero_nat.mul_left d).add_right (U*(3*D*R)^2)
    rw [mul_zero,zero_add,show d*(U*(3*D*R^2*Z+d))+U*(3*D*R)^2=U*d^2+E*(3*D*U*R^2) by unfold E;ring] at h
    have h' := (dvd_mul_right E (3*D*U*R^2)).modEq_zero_nat.add_left (U*d^2)
    rw [add_zero] at h'
    exact h'.symm.trans h
  exact (Nat.pow_left_inj (by decide : 2≠0)).mp (Nat.mul_left_cancel hu (eq.eq_of_lt_of_lt hbig hsmall))

theorem exclude109 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (he : t=3*(x+1)+2) : False := by
  obtain ⟨B,hb,hb',hc,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  have hv := hq.2.2
  rw [hb',Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
  have ha := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
  have htX : 3≤t*(x+1) := by nlinarith
  let W := t*(x+1)-3
  have hW : W+3=t*(x+1) := Nat.sub_add_cancel htX
  have hB : 2*B=(x+1)*W := by
    rw [he] at hc hW
    linarith only [hc,congrArg ((x+1)* ·) hW]
  have hW0 : W≠0 := by intro hw;rw [hw,mul_zero] at hB;omega
  have hh := congrArg (fun z : ℕ => z.factorization q) hB
  dsimp only at hh
  rw [Nat.factorization_mul (by decide) (by omega), Nat.factorization_mul (by omega) hW0,
    Finsupp.add_apply,Finsupp.add_apply] at hh
  have hqw := Nat.dvd_of_factorization_pos (show W.factorization q≠0 by omega)
  have hq3 : q∣3 := (Nat.dvd_add_right hqw).mp (by rw [hW];exact dvd_mul_of_dvd_right hq.2.1 _)
  have := (Nat.prime_dvd_prime_iff_eq hq.1 Nat.prime_three).mp hq3
  exact exceptionFree109 hx hxy hs ht (this ▸ hq.2.1) he
end Stage109
