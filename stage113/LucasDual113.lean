import FiniteAlt112

/-! Linear tests at arbitrary depth for the two endpoints together. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

/-- Lucas coefficients for the shifted quadratic, depending on the slope alone. -/
def lucasDual113 (u v : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k+2 => (2*v+u)*lucasDual113 u v (k+1) - v*(2*u+v)*lucasDual113 u v k

/-- The order k+1 test is linear in the two central multipliers. -/
def testDual113 (u v d n : ℤ) (k : ℕ) : ℤ :=
  lucasDual113 u v (k+1)*(n-d) + d*(2*u+v)*lucasDual113 u v k

theorem seriesDual113 {u v d n L Q : ℤ}
    (ev : v=d*L) (eq : d^2*Q=L*n^2+u*(n+d)) (k : ℕ) :
    Q ∣ testDual113 u v d n k - (n-d)*(L*(d-n))^k := by
  let z := L*(d-n)
  have he : z^2-(2*v+u)*z+v*(2*u+v) = L*d^2*Q := by
    unfold z
    rw [ev,mul_assoc L,eq]
    ring
  change Q ∣ testDual113 u v d n k - (n-d)*z^k
  induction k using Nat.twoStepInduction with
  | zero => simp [testDual113,lucasDual113]
  | one =>
    refine ⟨d^2,?_⟩
    unfold z
    simp only [testDual113,lucasDual113,pow_one]
    rw [ev,mul_comm Q,eq]
    ring
  | more k ih jh =>
    have et : testDual113 u v d n (k+2) =
        (2*v+u)*testDual113 u v d n (k+1) - v*(2*u+v)*testDual113 u v d n k := by
      simp only [testDual113,lucasDual113]
      ring
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨(2*v+u)*b-v*(2*u+v)*a-(n-d)*z^k*L*d^2,?_⟩
    rw [et]
    linear_combination (2*v+u)*hb - v*(2*u+v)*ha - (n-d)*z^k*he

/-- Exact divisibility even at the ramified prime and the even endpoint. -/
theorem exactDual113 {u v d n L Q H M : ℕ}
    (ev : v=d*L) (eq : d^2*Q=L*n^2+u*(n+d)) (en : n=d+u*H)
    (hM : M∣Q) (hcu : M.Coprime u) (k : ℕ) :
    (M : ℤ) ∣ testDual113 u v d n k ↔ M ∣ L^k*H^(k+1) := by
  have ha : (Q : ℤ) ∣ testDual113 u v d n k -
      ((n : ℤ)-d)*(L*((d : ℤ)-n))^k :=
    seriesDual113 (by exact_mod_cast ev) (by exact_mod_cast eq) k
  have hb := dvd_trans (Int.natCast_dvd_natCast.mpr hM) ha
  have h : (M : ℤ) ∣ testDual113 u v d n k ↔
      (M : ℤ) ∣ ((n : ℤ)-d)*(L*((d : ℤ)-n))^k := by
    constructor
    · intro he
      simpa only [sub_sub_cancel] using dvd_sub he hb
    intro he
    simpa only [sub_add_cancel] using dvd_add hb he
  rw [h,Int.natCast_dvd]
  have hid : ((n : ℤ)-d)*(L*((d : ℤ)-n))^k =
      (-1:ℤ)^k * (↑(u^(k+1)*(L^k*H^(k+1))) : ℤ) := by
    rw [en]
    push_cast
    rw [show (↑d:ℤ)+u*H-d=u*H by ring, show (↑d:ℤ)-(d+u*H) = -1*(u*H) by ring]
    simp only [mul_pow,pow_succ]
    ring
  rw [hid]
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,
    one_pow,one_mul,Int.natAbs_natCast]
  exact ⟨(hcu.pow_right _).dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

/-- Only 3 can prevent the coefficient of the central numerator being a unit. -/
theorem unitDual113 {u v q : ℕ} (hc : u.Coprime v) (hq : q.Prime)
    (hE : q∣2*u+v) (h3 : q≠3) (k : ℕ) :
    ¬ (q : ℤ) ∣ lucasDual113 u v (k+1) := by
  have hqu : ¬q∣u := by
    intro h
    have hv := (Nat.dvd_add_right (dvd_mul_of_dvd_right h 2)).mp hE
    exact hq.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd h hv)
  have hj : ¬q∣2*v+u := by
    intro h
    have h' := Nat.dvd_sub (dvd_mul_of_dvd_right hE 2) h
    rw [show 2*(2*u+v)-(2*v+u)=3*u by omega] at h'
    exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((hq.dvd_mul.mp h').resolve_right hqu))
  induction k with
  | zero =>
    simp only [lucasDual113]
    exact_mod_cast hq.not_dvd_one
  | succ k ih =>
    rw [lucasDual113]
    intro h
    have hd : (q : ℤ) ∣ 2*u+v := by exact_mod_cast hE
    have ht := dvd_add h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd (v:ℤ))
      (lucasDual113 u v k))
    rw [sub_add_cancel] at ht
    have hp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
    have hj' : ¬ (q : ℤ) ∣ 2*v+u := by exact_mod_cast hj
    exact ih ((hp.dvd_mul.mp ht).resolve_left hj')

end Stage113
