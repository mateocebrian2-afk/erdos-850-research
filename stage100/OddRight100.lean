import DetSquare99

/-! Conditional exclusion of even right exponents when a ≥ 3.
The classification of X^k + 1 = 2Y² is isolated as an explicit hypothesis. -/
namespace Stage100

def squarePlus100 : Prop :=
  ∀ X Y k : ℕ, 1<X → 1<Y → 2<k → X^k+1=2*Y^2 → X=23 ∧ Y=78 ∧ k=3

theorem oddRight100 {A B a c v : ℕ} (hs : squarePlus100) (hA : 1<A) (hB : 1<B)
    (h4 : B%4=1) (ha : 3≤a) (hc : 0<c) (hv : 2≤v) (he : A^a+1=2^v*B^c) :
    Odd c := by
  by_contra hn
  have hc2 : c%2=0 := by rw [Nat.odd_iff] at hn; omega
  by_cases hv2 : v%2=0
  · have := Stage99.normalSquare99 hA (by omega) (by omega) he hv2 hc2
    omega
  let r := (v-1)/2
  have hr : r*2+1=v := by unfold r; omega
  have hc' : c/2*2=c := by omega
  have hy : 1<2^r*B^(c/2) :=
    (Nat.one_lt_pow (by omega : c/2≠0) hB).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have he' : A^a+1=2*(2^r*B^(c/2))^2 := by
    rw [he,mul_pow,←pow_mul,←pow_mul,hc',←mul_assoc,←pow_succ',hr]
  have h78 := (hs A _ a hA hy (by omega) he').2.1
  have h4' : B^(c/2)%4=1 := by rw [Nat.pow_mod,h4,one_pow]; decide
  by_cases hr1 : r=1
  · rw [hr1,pow_one] at h78
    omega
  have h4d : 4∣78 := by
    rw [←h78]
    exact dvd_mul_of_dvd_left (show 2^2∣2^r from pow_dvd_pow _ (by omega)) _
  omega

end Stage100
