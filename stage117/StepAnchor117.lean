import DerivAnchor117
import DigitAnchor117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

theorem stepAnchor117 {u v z i p b L m : ℕ} (hu : 0<u) (hv : 0<v)
    (hne : u≠v) (hu4 : u≠4*v) (hi : i≤2) (hp : p.Prime)
    (hb : v+4*u*(u+v)<2^b) (hL : ¬p∣L) (hm : 3*b≤m)
    (ht : p^m∣poly112 z u v i) :
    ∃ w : ℕ, z ≡ w [MOD v*(L*p^b)] ∧ p^(m+1)∣poly112 w u v i := by
  let D := slopeAnchor117 u z i
  have hd : 0<D := Nat.mul_pos hu (by omega)
  let a := D.factorization p
  let c := D/p^a
  let A := v/p^(v.factorization p)*L
  have hd' : D=p^a*c := (Nat.ordProj_mul_ordCompl_eq_self D p).symm
  have ha : a<b := by
    by_contra! h
    exact derivAnchor117 hu hne hu4 hi hp hb ((pow_dvd_pow _ (by omega : b≤m)).trans ht)
      ((pow_dvd_pow p h).trans (Nat.ordProj_dvd D p))
  have hc : ¬p∣c*A := fun h =>
    (hp.dvd_mul.mp h).elim (Nat.not_dvd_ordCompl hp hd.ne') fun h' =>
      (hp.dvd_mul.mp h').elim (Nat.not_dvd_ordCompl hp hv.ne') hL
  obtain ⟨y,hy⟩ := ht
  obtain ⟨s,hs⟩ := digitAnchor117 hp hc y
  let d := p^(m-a)*(A*s)
  have he : v*(L*p^b)∣d := scaleAnchor117 (smallAnchor117 hv hp (by omega)) ha hm s
  refine ⟨z+d,by simpa only [add_zero] using (he.modEq_zero_nat.add_left z).symm,?_⟩
  rw [taylorAnchor117 hi]
  apply dvd_add
  · have hdm : D*d=p^m*(c*A*s) := by
      unfold d
      rw [hd',show p^a*c*(p^(m-a)*(A*s))=p^a*p^(m-a)*(c*A*s) by ring,←pow_add,
        Nat.add_sub_of_le (by omega : a≤m)]
    change p^(m+1)∣poly112 z u v i + D*d
    rw [hdm,hy,←mul_add,pow_succ]
    exact Nat.mul_dvd_mul (dvd_refl _) hs
  apply dvd_mul_of_dvd_right
  unfold d
  rw [mul_pow,←pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

end Stage117
