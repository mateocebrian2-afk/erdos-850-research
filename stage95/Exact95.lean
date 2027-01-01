import Gap95

/-! At the symmetric pair of caps (2,2), the core recovers the full
    discrepancy between the two sides of the divisibility. -/
namespace Stage95

private theorem factorTwo {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (p : ℕ) :
    (part95 x y 2).factorization p = x.factorization p - 2*y.factorization p := by
  unfold part95
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hx.ne' (by positivity), Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem localExact95 {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x*y*core95 x y = Nat.gcd x y ^ 3 * part95 x y 2 * part95 y x 2 := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hz := corePos95 hx y
  have hd := partPos95 hx y 2
  have hn := partPos95 hy x 2
  apply Nat.factorization_inj
  · change _ ≠ 0
    positivity
  · change _ ≠ 0
    positivity
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul hx.ne' hy.ne',
    Nat.factorization_mul (by positivity) hn.ne',
    Nat.factorization_mul (by positivity) hd.ne',
    Nat.factorization_pow, Nat.factorization_gcd hx.ne' hy.ne']
  apply Finsupp.ext
  intro p
  simp only [Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,
    valuationCore95 hx hy, factorTwo hx hy, factorTwo hy hx]
  omega

theorem exactGap95 {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    block95 x * block95 y * quiet95 x y =
      mass95 x y ^ 3 * tail95 x y 2 * tail95 y x 2 := by
  calc
    _ = x*y*core95 x y * ((x+1)*(y+1)*core95 (x+1) (y+1)) *
        ((x+2)*(y+2)*core95 (x+2) (y+2)) := by unfold block95 quiet95; ring
    _ = _ := by
      rw [localExact95 hx hy,localExact95 (by omega) (by omega),
          localExact95 (by omega) (by omega)]
      unfold mass95 tail95
      ring

end Stage95

#print axioms Stage95.localExact95
#print axioms Stage95.exactGap95
