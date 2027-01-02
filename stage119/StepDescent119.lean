import UnitDescent119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem stepDescent119 {u m : ℕ} {S : primes118} {a : values118}
    {e : signedExps118} {w : exps118} {i : Fin 3}
    (hs : disjoint118 S) (he : exactDescent119 u S a e)
    (hu : ∀ j, j≠i → ∀ q ∈ S j, Nat.Coprime q m)
    (hr : ∀ j, j≠i → ∀ q ∈ S j, e j q ≡ (w j q:ℤ) [ZMOD (m.totient:ℤ)])
    (hw : eq118 u m (term118 S a w)) (hd : m∣term118 S a w i) :
    m∣2*term118 S a (posDescent119 e) i := by
  let X := term118 S a (posDescent119 e)
  let Y := denDescent119 S e
  let T := term118 S a w
  have H (j) (hj : j≠i) : (X j:ZMod m) = (T j:ZMod m)*Y j := by
    rw [←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (unitDescent119 (hu j hj) (hr j hj))
  have C (j) (hj : j≠i) : m.Coprime (Y j) := by
    apply Nat.coprime_prod_right_iff.mpr
    exact fun q hq => (hu j hj q hq).symm.pow_right _
  have hx : (X 0:ZMod m)*(Y 1*Y 2) + (X 2:ZMod m)*(Y 0*Y 1) =
      2*((X 1:ZMod m)*(Y 0*Y 2)) + 2*u*((Y 0:ZMod m)*Y 1*Y 2) := by
    have hh := congrArg (fun n : ℕ => (n:ZMod m)) (clearDescent119 hs he)
    dsimp only at hh
    push_cast at hh
    exact hh
  have h0 : (T i:ZMod m)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  change T 0 + T 2 ≡ 2*T 1 + 2*u [MOD m] at hw
  rw [←ZMod.natCast_eq_natCast_iff] at hw
  push_cast at hw

  fin_cases i
  · apply ((C 1 (by decide)).mul_right (C 2 (by decide))).dvd_of_dvd_mul_right
    rw [H 1 (by decide),H 2 (by decide)] at hx
    change (T 0 : ZMod m)=0 at h0
    rw [h0] at hw
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (↑(2*X 0*(Y 1*Y 2)):ZMod m)=0
    push_cast
    linear_combination 2*hx - 2*Y 0*Y 1*Y 2*hw
  · apply ((C 0 (by decide)).mul_right (C 2 (by decide))).dvd_of_dvd_mul_right
    rw [H 0 (by decide),H 2 (by decide)] at hx
    change (T 1 : ZMod m)=0 at h0
    rw [h0] at hw
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (↑(2*X 1*(Y 0*Y 2)):ZMod m)=0
    push_cast
    linear_combination -hx + (Y 0:ZMod m)*Y 1*Y 2*hw
  · apply ((C 0 (by decide)).mul_right (C 1 (by decide))).dvd_of_dvd_mul_right
    rw [H 0 (by decide),H 1 (by decide)] at hx
    change (T 2 : ZMod m)=0 at h0
    rw [h0] at hw
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (↑(2*X 2*(Y 0*Y 1)):ZMod m)=0
    push_cast
    linear_combination 2*hx - 2*Y 0*Y 1*Y 2*hw

end Stage119
