import Gap95

/-! The part of the gap supported on changed primes divides the common mass.
    There are no support or parity assumptions. -/
namespace Stage95

private theorem coprimeGap {d n : ℕ} (h : Nat.Coprime d n) (hle : d ≤ n) :
    Nat.Coprime (d*n) (n-d) := by
  apply Nat.Coprime.mul_left
  · apply Nat.eq_one_of_dvd_coprimes h (Nat.gcd_dvd_left d (n-d))
    have hd := Nat.gcd_dvd_left d (n-d)
    have he := Nat.gcd_dvd_right d (n-d)
    simpa only [Nat.sub_add_cancel hle] using dvd_add he hd
  · apply Nat.eq_one_of_dvd_coprimes h _ (Nat.gcd_dvd_left n (n-d))
    have hn := Nat.gcd_dvd_left n (n-d)
    have he := Nat.gcd_dvd_right n (n-d)
    simpa only [show n-(n-d)=d by omega] using Nat.dvd_sub hn he

theorem stripLocal95 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (k : ℕ) :
    Nat.gcd (y-x) ((part95 x y 1 * part95 y x 1)^k) ∣ Nat.gcd x y := by
  let g := Nat.gcd x y
  let d := part95 x y 1
  let n := part95 y x 1
  have hd : g*d = x := by
    unfold d g part95
    rw [pow_one, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hn : g*n = y := by
    unfold n g part95
    rw [pow_one, Nat.gcd_comm y x, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have hcop : Nat.Coprime d n := by
    unfold d n part95
    rw [pow_one, pow_one, Nat.gcd_comm y x]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx)
  have hle : d ≤ n := by
    by_contra! h
    have := Nat.mul_le_mul_left g h.le
    omega
  have hc := (coprimeGap hcop hle).pow_left k
  have he : g*(n-d) = y-x := by rw [Nat.mul_sub, hn, hd]
  apply (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right (y-x) ((d*n)^k)) hc).dvd_of_dvd_mul_right
  change Nat.gcd (y-x) ((d*n)^k) ∣ g * (n-d)
  rw [he]
  exact Nat.gcd_dvd_left _ _

/-- All powers are allowed, even when a changed prime occurs at two sites. -/
theorem strip95 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (k : ℕ) :
    Nat.gcd (y-x) ((tail95 x y 1 * tail95 y x 1)^k) ∣ mass95 x y := by
  let L (i : ℕ) := (part95 (x+i) (y+i) 1 * part95 (y+i) (x+i) 1)^k
  have site (i : ℕ) : Nat.gcd (y-x) (L i) ∣ Nat.gcd (x+i) (y+i) := by
    have h := stripLocal95 (by omega : 0 < x+i) (by omega : x+i < y+i) k
    rwa [show y+i-(x+i) = y-x by omega] at h
  have he : (tail95 x y 1 * tail95 y x 1)^k = L 0 * L 1 * L 2 := by
    unfold tail95 L
    simp only [add_zero, mul_pow]
    ring
  rw [he]
  exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (mul_dvd_mul
    ((Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (mul_dvd_mul (site 0) (site 1))) (site 2))

theorem stripBound95 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (k : ℕ) :
    tail95 x y 1 * Nat.gcd (y-x) ((tail95 x y 1 * tail95 y x 1)^k) ∣ block95 x := by
  rw [← splitGap95 x y]
  exact mul_dvd_mul (dvd_refl _) (strip95 hx hxy k)

end Stage95
