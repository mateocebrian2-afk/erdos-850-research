import Forms95
import ScaledGap95

namespace Stage95
set_option maxHeartbeats 1400000

private theorem localF {a b z : ℤ} (h : ℤ) (d : a∣z*b^2) (e : b∣z*a^3) :
    (a*b)^2 ∣ z^2*f95 a b h := by
  obtain ⟨v,hv⟩ := d
  obtain ⟨u,hu⟩ := e
  refine ⟨u^2 - 8*a^2*u*z + 20*a^4*z^2 - 8*a*u*h*z - 20*a^3*b*z^2 + 30*a^3*h*z^2
    - 6*u*h^2*z - 50*a^2*b*h*z^2 + 20*a^2*h^2*z^2 - 68*a*b*h^2*z^2
    - 12*a*h^3*z^2 + 17*b^2*h^2*z^2 - 18*b*h^3*z^2 - 7*h^4*z^2
    - 6*b*v*h^2*z + 2*v*h^3*z + v^2*h^2, ?_⟩
  let L (m n : ℤ) := a^2*m^2 - 8*a^4*b*m*z + 20*a^6*b^2*z^2 - 8*a^3*b*m*h*z
    - 20*a^5*b^3*z^2 + 30*a^5*b^2*h*z^2 - 6*a^2*b*m*h^2*z - 50*a^4*b^3*h*z^2
    + 20*a^4*b^2*h^2*z^2 - 68*a^3*b^3*h^2*z^2 - 12*a^3*b^2*h^3*z^2 + 17*a^2*b^4*h^2*z^2
    - 18*a^2*b^3*h^3*z^2 - 7*a^2*b^2*h^4*z^2 - 6*a*b^3*n*h^2*z + 2*a*b^2*n*h^3*z + b^2*n^2*h^2
  calc
    _ = L (z*a^3) (z*b^2) := by unfold L f95; ring
    _ = L (b*u) (a*v) := by rw [hu,hv]
    _ = _ := by unfold L; ring

private theorem localJ {a b z : ℤ} (h : ℤ) (d : a∣z*b^2) (e : b∣z*a^3) :
    a*b ∣ z*j95 a b h := by
  obtain ⟨v,hv⟩ := d
  obtain ⟨u,hu⟩ := e
  refine ⟨2*a*u + 5*u*h + 10*a*h^2*z - 9*b*h^2*z + h^3*z + 3*v*h^2, ?_⟩
  let L (m n : ℤ) := 2*a^2*m + 5*a*m*h + 10*a^2*b*h^2*z - 9*a*b^2*h^2*z + a*b*h^3*z + 3*b*n*h^2
  calc
    _ = L (z*a^3) (z*b^2) := by unfold L j95; ring
    _ = L (b*u) (a*v) := by rw [hu,hv]
    _ = _ := by unfold L; ring

theorem partDiv95 {a b k e : ℕ} (H : part95 a b k ∣ e) : a ∣ e*b^k := by
  rw [mul_comm]
  exact (Nat.dvd_mul_of_div_dvd (Nat.gcd_dvd_left _ _) H).trans
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl _))

private theorem divisors (a b : ℕ) :
    (a:ℤ) ∣ (charge95 a b:ℤ)*b^2 ∧ (b:ℤ) ∣ (charge95 a b:ℤ)*a^3 := by
  have t : a ∣ charge95 a b*b^2 := partDiv95 (dvd_mul_right _ _)
  have s : b ∣ charge95 a b*a^3 := partDiv95 (dvd_mul_left _ _)
  exact_mod_cast And.intro t s

private def cut (a b : ℕ) := Nat.gcd a (b^2) * b

private theorem restore (a b : ℕ) : part95 a b 2 * cut a b = a*b := by
  unfold cut part95
  rw [←mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

private theorem cross (a b h : ℕ) :
    (cut a b).gcd (cut (a+h) (b+h)) ∣ h^3 := by
  have c (m n : ℕ) : cut m n ∣ n^3 := by
    rw [show n^3 = n^2*n by ring]
    exact mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl _)
  have f : (cut a b).gcd (cut (a+h) (b+h)) ∣ (b^3).gcd ((b+h)^3) :=
    (Nat.gcd_dvd_gcd_of_dvd_left _ (c _ _)).trans (Nat.gcd_dvd_gcd_of_dvd_right _ (c _ _))
  rw [Nat.pow_gcd_pow] at f
  exact f.trans (pow_dvd_pow_of_dvd
    ((Nat.dvd_add_right (Nat.gcd_dvd_left b (b+h))).mp (Nat.gcd_dvd_right _ _)) 3)

private theorem shrink {a b n : ℕ} {f : ℤ} (ha : 0 < a)
    (d : ((a:ℤ)*b)^n ∣ (charge95 a b:ℤ)^n*f) :
    (cut a b)^n ∣ (part95 b a 3)^n*f.natAbs := by
  have d' : (((a*b)^n:ℕ):ℤ) ∣ ((charge95 a b^n:ℕ):ℤ)*f := by push_cast; exact d
  have dn : (a*b)^n ∣ charge95 a b^n*f.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr d'
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos (partPos95 ha b 2) n)
  rw [←mul_pow,restore,←mul_assoc,←mul_pow]
  exact dn

private theorem joinBound {a b h n : ℕ} {f : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hh : h=1 ∨ h=2) (hf : 0<f)
    (d : ((a:ℤ)*b)^n ∣ (charge95 a b:ℤ)^n*f)
    (e : (((a:ℤ)+h)*(b+h))^n ∣ (charge95 (a+h) (b+h):ℤ)^n*f) :
    ((a:ℤ)*b)^(2*n) ≤ 8^n*((charge95 a b * charge95 (a+h) (b+h):ℕ):ℤ)^n*f := by
  have dn := shrink ha d
  have en : cut (a+h) (b+h)^n ∣ part95 (b+h) (a+h) 3^n*f.natAbs := by
    apply shrink (by omega)
    push_cast
    exact e
  have hd : cut a b^n * cut (a+h) (b+h)^n ∣
      (h^3)^n*((part95 b a 3 * part95 (b+h) (a+h) 3)^n*f.natAbs) := by
    rw [←Nat.gcd_mul_lcm, Nat.pow_gcd_pow]
    apply mul_dvd_mul (pow_dvd_pow_of_dvd (cross a b h) n)
    rw [mul_pow]
    apply Nat.lcm_dvd
    · rw [mul_comm (part95 b a 3 ^ n),mul_assoc]
      exact dvd_mul_of_dvd_right dn _
    · rw [mul_assoc]
      exact dvd_mul_of_dvd_right en _
  let L := charge95 a b * charge95 (a+h) (b+h)
  have hm : (a*b)^n * ((a+h)*(b+h))^n ∣ (h^3)^n*L^n*f.natAbs := by
    have t := mul_dvd_mul (dvd_refl ((part95 a b 2 * part95 (a+h) (b+h) 2)^n)) hd
    rw [←mul_pow, ←mul_pow, mul_mul_mul_comm (part95 a b 2) _ (cut a b),restore,restore,mul_pow (a*b)] at t
    refine t.trans (dvd_of_eq ?_)
    unfold L charge95
    simp only [mul_pow]
    ring
  have h0 : 0<h := by omega
  have h1 : 0 < f.natAbs := Int.natAbs_pos.mpr hf.ne'
  have h2 : h^3 ≤ 8 := by rcases hh with rfl|rfl <;> decide
  have h3 : 0 < L := Nat.mul_pos (chargePos95 ha hb) (chargePos95 (by omega) (by omega))
  have res : (a*b)^(2*n) ≤ 8^n*L^n*f.natAbs := by
    calc
      _ = (a*b)^n*(a*b)^n := by rw [two_mul,pow_add]
      _ ≤ (a*b)^n*((a+h)*(b+h))^n := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) n)
      _ ≤ _ := (Nat.le_of_dvd (by positivity) hm).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 n)))
  have hz : (((a*b)^(2*n):ℕ):ℤ) ≤ ((8^n*L^n*f.natAbs:ℕ):ℤ) := by exact_mod_cast res
  push_cast at hz
  simpa only [Int.natCast_natAbs,abs_of_pos hf] using hz

theorem joinF95 {a b h L : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : h=1 ∨ h=2)
    (hL : L = charge95 a b * charge95 (a+h) (b+h)) (hf : 0 < -f95 a b h) :
    (a:ℤ)^4*b^4 ≤ 64*(L:ℤ)^2*(-f95 a b h) := by
  have t := localF (h:ℤ) (divisors a b).1 (divisors a b).2
  have u := localF (-(h:ℤ)) (divisors (a+h) (b+h)).1 (divisors (a+h) (b+h)).2
  push_cast at u
  rw [flipF95] at u
  rw [hL,←mul_pow]
  apply joinBound (n:=2) ha hb hh hf
  · rw [mul_neg]; exact dvd_neg.mpr t
  · rw [mul_neg]; exact dvd_neg.mpr u

theorem joinJ95 {a b h L : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : h=1 ∨ h=2)
    (hL : L = charge95 a b * charge95 (a+h) (b+h)) (hf : 0 < j95 a b h) :
    (a:ℤ)^2*b^2 ≤ 8*(L:ℤ)*j95 a b h := by
  have t := localJ (h:ℤ) (divisors a b).1 (divisors a b).2
  have u := localJ (-(h:ℤ)) (divisors (a+h) (b+h)).1 (divisors (a+h) (b+h)).2
  push_cast at u
  rw [flipJ95] at u
  rw [hL,←mul_pow]
  simpa only [pow_one] using joinBound (n:=1) ha hb hh hf
    (by simpa only [pow_one] using t) (by simpa only [pow_one] using u)

end Stage95
