import All104

/-! A rational interval of length three. The two tails are bounded
in terms of the same numerator and denominator of the left endpoint. -/
namespace Stage104
open Stage95 Stage96 Stage98
set_option maxHeartbeats 1700000

private theorem floorScalar104 {a b n r : ℕ} (hr : 2*n ≤ r) (ha : n*a≤r*b) :
    2*n*(a-min a b) + r*(a-min a (2*b)) ≤
    r*(a-min a b) + n*(a-min a (2*b)) := by
  rcases le_or_gt a b with h|h
  · rw [min_eq_left h,min_eq_left (show a≤2*b by omega)]
    simp
  rw [min_eq_right h.le]
  rcases le_or_gt a (2*b) with h2|h2
  · rw [min_eq_left h2,Nat.sub_self,mul_zero,mul_zero,add_zero,add_zero]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [min_eq_right h2.le]
  have h1 : a-b+b=a := by omega
  have h3 : a-2*b+2*b=a := by omega
  nlinarith only [ha,congrArg (n*·) h1,congrArg (r*·) h1,congrArg (n*·) h3,congrArg (r*·) h3]

private theorem floorBound104 {a b n r : ℕ} (ha : 0<a) (hb : 0<b) (hr : 2*n≤r)
    (hd : a^n ∣ b^r) :
    (part95 a b 1)^(2*n)*(part95 a b 2)^r ≤ (part95 a b 1)^r*(part95 a b 2)^n := by
  have hp := partPos95 ha b 1
  have hq := partPos95 ha b 2
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  have he := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hd p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  unfold part95
  simp only [Nat.factorization_pow,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd ha.ne' (pow_ne_zero _ hb.ne'), Finsupp.tsub_apply,
    Finsupp.inf_apply,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,one_mul]
  exact floorScalar104 hr he

private theorem ceilBound104 {a b n r : ℕ} (ha : 0<a) (hb : 0<b)
    (hd : b^r ∣ a^(3*r+n)) : (part95 b a 3)^(3*r+n) ≤ b^n := by
  have hp := partPos95 hb a 3
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  have he := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hd p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he
  unfold part95
  simp only [Nat.factorization_pow,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hb.ne' (pow_ne_zero _ ha.ne'), Finsupp.tsub_apply,
    Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : b.factorization p ≤ 3*a.factorization p
  · rw [min_eq_left h,Nat.sub_self,mul_zero]; exact Nat.zero_le _
  rw [min_eq_right (by omega)]
  have hv := Nat.sub_add_cancel (le_of_not_ge h)
  nlinarith only [he,congrArg ((3*r+n)*·) hv]


theorem tailsBand104 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 2*n ≤ r) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    (tail95 x y 1)^n * (Nat.gcd (tail95 x y 1) (y-x))^n ≤
      (Nat.gcd (tail95 x y 1) (y-x))^r ∧
    (tail95 y x 3)^(3*r+n) ≤ (block95 y)^n := by
  have hy := hx.trans hxy
  constructor
  · let D := tail95 x y 1
    let H := Nat.gcd D (y-x)
    let K := tail95 x y 2
    have hc : K*H=D := by
      have hh := collapse95 hx hy (Or.inl (show x+(y-x)=y by omega))
        (hs 0 (by decide) 2 Nat.prime_two) 1
      rwa [pow_one] at hh
    have hl (i : ℕ) (hi : i≤2) := floorBound104 (by omega : 0<x+i)
      (by omega : 0<y+i) hr (hb i hi).1
    have he : D^(2*n)*K^r ≤ D^r*K^n := by
      unfold D K tail95
      simp only [mul_pow]
      have hh := Nat.mul_le_mul (Nat.mul_le_mul (hl 0 (by decide)) (hl 1 (by decide)))
        (hl 2 (by decide))
      simp only [add_zero] at hh
      convert hh using 1 <;> ring
    change D^n*H^n ≤ H^r
    have hp : 0<K := tailPos95 hx y 2
    rw [←hc,mul_pow]
    rw [←hc,mul_pow,mul_pow,show 2*n=n+n by omega,pow_add,pow_add] at he
    apply Nat.le_of_mul_le_mul_right _ (show 0<K^r*K^n by positivity)
    convert he using 1 <;> ring
  have hu (i : ℕ) (hi : i≤2) := ceilBound104 (by omega : 0<x+i)
    (by omega : 0<y+i) (hb i hi).2
  unfold tail95
  rw [mul_pow,mul_pow]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (hu 0 (by decide)) (hu 1 (by decide)))
    (hu 2 (by decide))).trans (by rw [←mul_pow,←mul_pow]; exact le_rfl)

theorem powerBand104 {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hn : 0<n)
    (hr : 3*n ≤ r) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    cap104 x y ∧
    (tail95 x y 1)^n * (Nat.gcd (tail95 x y 1) (y-x))^n ≤
      (Nat.gcd (tail95 x y 1) (y-x))^r ∧
    (tail95 y x 3)^r ≤ (y+1)^n := by
  have hy := hx.trans hxy
  refine ⟨?_,?_,?_⟩
  · intro i hi p _ _
    have he := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr (hb i hi).2 p
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he
    apply Nat.le_of_mul_le_mul_left _ (show 0<r by omega)
    nlinarith only [he,Nat.mul_le_mul_right ((x+i).factorization p) hr]
  · exact (tailsBand104 hx hxy (by omega : 2*n≤r) hs hb).1
  have hu := (tailsBand104 hx hxy (by omega : 2*n≤r) hs hb).2
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  rw [←pow_mul,mul_comm r,←pow_mul,mul_comm n,pow_mul (y+1)]
  exact (Nat.pow_le_pow_right (tailPos95 hy x 3) (by omega : 3*r≤3*r+n)).trans
    (hu.trans (Nat.pow_le_pow_left (by unfold block95; nlinarith) n))
end Stage104
