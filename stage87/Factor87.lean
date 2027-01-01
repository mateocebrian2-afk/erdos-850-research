import Inverse41
import Pair38

namespace Stage87
open Polynomial Finset Cubic850.N38 Erdos850.N40 Erdos850.N41

/-- All the primes in this open interval contribute to both cubic polynomials. -/
def G (n : ℕ) : ℕ :=
  ∏ p ∈ (Ioc n ((3*n-1)/2)).filter Nat.Prime, p

theorem G_pos (n : ℕ) : 0 < G n := by
  exact prod_pos fun p hp => (mem_filter.mp hp).2.pos

theorem G_odd (n : ℕ) : Odd (G n) := by
  unfold G
  refine prod_induction _ Odd (fun _ _ => Odd.mul) odd_one ?_
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  exact (mem_filter.mp hp).2.odd_of_ne_two (by omega)

theorem cubic_window {p n : ℕ} (hp : p.Prime) (hl : n < p) (hu : 2*p < 3*n) :
    ∀ s k, k ≤ n → p ∣ primeCoeff 3 n s k := by
  have hn : 3 ≤ n := by omega
  have hne : p ≠ 3 := by omega
  have hB : 3*n+1 < p*p := by nlinarith
  obtain ⟨z,hz,hzp,hcong⟩ := inversePrime Nat.prime_three hp hne
  apply (primeCommonIff Nat.prime_three hp hne (by omega : 1 ≤ n) hB hz hzp hcong).mpr
  rw [Nat.mod_eq_of_lt hl]
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 3*z)).mp hcong.symm
  have ht1 : p ≤ p*t := by
    have : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ht; omega)
    exact Nat.le_mul_of_pos_right _ this
  have ht2 : p*t ≤ p*2 := by
    apply Nat.mul_le_mul_left
    by_contra! h
    have := Nat.mul_le_mul_left p (show 3 ≤ t by omega)
    omega
  omega

theorem G_dvd_coeff (n : ℕ) (s : Bool) {k : ℕ} (hk : k ≤ n) :
    G n ∣ primeCoeff 3 n s k := by
  refine prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (mem_filter.mp hp).2) ?_
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  exact cubic_window (mem_filter.mp hp).2 hl (by omega) s k hk

theorem G_dvd_poly (n : ℕ) (s : Bool) (S : ℤ) :
    C (G n : ℤ) ∣ primeHomPoly 3 n s S := by
  apply primeHomPolyDvd
  intro k hk
  exact_mod_cast G_dvd_coeff n s hk

noncomputable section

/-- Two integral polynomials after division by the prime product. -/
def reduced (n : ℕ) (s : Bool) : ℤ[X] :=
  Classical.choose (G_dvd_poly n s 125)

def rho (n : ℕ) : ℚ := (primeD 3 n : ℚ) * 125^n / G n

theorem rho_pos (n : ℕ) : 0 < rho n := by
  have := G_pos n
  unfold rho primeD
  positivity

theorem reduced_map (n : ℕ) (s : Bool) :
    (reduced n s).map (Int.castRingHom ℚ) =
      C (rho n) * (if s then padeA 3 n else padeB 3 n).comp (C (125:ℚ)⁻¹*X) := by
  have h : primeHomPoly 3 n s 125 = C (G n : ℤ) * reduced n s :=
    Classical.choose_spec (G_dvd_poly n s 125)
  have he := primeHomMap Nat.prime_three n s (by norm_num : (125:ℤ)≠0)
  rw [h,Polynomial.map_mul,map_C] at he
  have hg : (G n : ℚ) ≠ 0 := by exact_mod_cast (G_pos n).ne'
  apply mul_left_cancel₀ (show C (G n : ℚ) ≠ (0:ℚ[X]) from C_ne_zero.mpr hg)
  rw [←mul_assoc, ←map_mul, show (G n : ℚ) * rho n = (primeD 3 n : ℚ) * 125^n by
        unfold rho; field_simp]
  simpa using he

/-- Values at the cubic target -3.  The first coordinate of the
approximation pair is 5 times H n true. -/
def H (n : ℕ) (s : Bool) : ℤ := (reduced n s).eval (-3)

theorem H_eval (n : ℕ) (s : Bool) :
    (H n s : ℚ) = (primeD 3 n : ℚ) * 125^n / G n *
      (if s then padeA 3 n else padeB 3 n).eval (-3/125) := by
  unfold H
  rw [normalizedEval _ _ _ _ _ (reduced_map n s)]
  norm_num [rho]

theorem H_det (n : ℕ) :
    5 * H n true * H (n+1) false ≠ 5 * H (n+1) true * H n false := by
  apply normalizedDet _ _ _ _ (m:=3) (n:=n) (by decide) 5 (-3)
    (by norm_num) (by norm_num) (rho_pos n).ne' (rho_pos (n+1)).ne'
  · simpa using reduced_map n true
  · simpa using reduced_map n false
  · simpa using reduced_map (n+1) true
  · simpa using reduced_map (n+1) false

theorem H_direct {n c : ℕ} {x : ℤ} (hc : 7 ≤ c) (hk : c ≤ 14*n+7)
    (hx : x^3 ≡ -3 [ZMOD (2:ℤ)^c]) :
    (2:ℤ)^c ∣ 5*H n true - x*H n false := by
  have ho : Odd x := by
    have h2 := Int.modEq_iff_dvd.mp (hx.of_dvd (show (2:ℤ) ∣ 2^c from
      dvd_pow_self _ (by omega)))
    have hn : ¬ (2:ℤ) ∣ x := by
      intro hd
      have hd' : (2:ℤ) ∣ x^3 := dvd_pow hd (by decide)
      omega
    exact ⟨x/2, by omega⟩
  apply normalizedAnchor (reduced n true) (reduced n false) (m:=3) (n:=n)
    (v:=7) (by decide) (by decide) (a:=5) (by norm_num) ho (rho n)
    _ _ hc (by omega) (by decide) hx
  · simpa using reduced_map n true
  · simpa using reduced_map n false

theorem H_inverse {n c : ℕ} {y : ℤ} (hc : 7 ≤ c) (hk : c ≤ 14*n+7)
    (hy : 3*y^3 ≡ 1 [ZMOD (2:ℤ)^c]) :
    (2:ℤ)^c ∣ y*(5*H n true)+H n false := by
  let x : ℤ := -3*y^2
  have hx : x^3 ≡ -3 [ZMOD (2:ℤ)^c] := by
    convert (Int.ModEq.refl (-3:ℤ)).mul (hy.pow 2) using 1
    dsimp [x]
    ring
  have hxy : y*x ≡ -1 [ZMOD (2:ℤ)^c] := by
    convert hy.neg using 1
    dsimp [x]
    ring
  have D := H_direct hc hk hx
  have E := (Int.ModEq.refl y).mul (Int.modEq_zero_iff_dvd.mpr D)
  have L := (Int.ModEq.refl (y*(5*H n true))).sub
    (hxy.mul (Int.ModEq.refl (H n false)))
  have L' : y*(5*H n true-x*H n false) ≡
      y*(5*H n true)+H n false [ZMOD (2:ℤ)^c] := by
    convert L using 1 <;> ring
  exact Int.modEq_zero_iff_dvd.mp (L'.symm.trans (by simpa using E))

end
end Stage87

#print axioms Stage87.G_odd
#print axioms Stage87.G_dvd_coeff
#print axioms Stage87.reduced_map
#print axioms Stage87.H_eval
#print axioms Stage87.H_det
#print axioms Stage87.H_direct
#print axioms Stage87.H_inverse
