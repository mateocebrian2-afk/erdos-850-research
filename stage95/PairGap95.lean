import Gap95

/-! A pair of sites with downward cap 2 and upward cap 3 must have
    large relative height, even if the remaining site has no caps. -/
namespace Stage95
set_option maxHeartbeats 1500000

private theorem changedPrime {x y : ℕ} (hx : 0<x) (hy : 0<y) (hn : ¬ x∣y) :
    ∃ p : ℕ, p.Prime ∧ p∣x ∧ y.factorization p < x.factorization p := by
  by_contra h
  apply hn
  apply (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mp
  intro p
  by_contra! hlt
  have hp : p.Prime := by
    by_contra hc
    rw [Nat.factorization_eq_zero_of_not_prime x hc] at hlt
    omega
  exact h ⟨p,hp,Nat.dvd_of_factorization_pos (by omega),hlt⟩

/-- Either the whole lower entry divides the upper entry or their gcd
    contains two distinct primes. -/
theorem sixGcd95 {x y : ℕ} (hx : 6≤x) (hxy : x<y)
    (hs : ∀ p : ℕ, p.Prime → (p∣x ↔ p∣y)) : 6 ≤ Nat.gcd x y := by
  by_cases hd : x∣y
  · rw [Nat.gcd_eq_left hd]; exact hx
  have h0 : 0 < x := by omega
  have hy : 0 < y := h0.trans hxy
  have hnd : ¬ y ∣ x := fun h => hxy.not_ge (Nat.le_of_dvd h0 h)
  obtain ⟨p,hp,dp,hp'⟩ := changedPrime h0 hy hd
  obtain ⟨q,hq,dq,hq'⟩ := changedPrime hy h0 hnd
  have hpq : p ≠ q := by rintro rfl; omega
  have hp6 := hp.two_le
  have hq6 := hq.two_le
  have hl : 6 ≤ p*q := by
    rcases lt_or_gt_of_ne hpq with h|h
    · exact Nat.mul_le_mul hp6 (by omega : 3≤q)
    exact Nat.mul_le_mul (by omega : 3≤p) hq6
  apply hl.trans
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y h0)
  exact ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_gcd dp ((hs p hp).mp dp)) (Nat.dvd_gcd ((hs q hq).mpr dq) dq)

theorem localFive95 {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (h : ∀ p : ℕ, p.Prime →
      x.factorization p ≤ 2*y.factorization p ∧ y.factorization p ≤ 3*x.factorization p) :
    x^2*y ∣ Nat.gcd x y ^ 5 := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_mul (by positivity) hy.ne', Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_gcd hx.ne' hy.ne']
  intro p
  simp only [Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · have := h p hp
    omega
  rw [Nat.factorization_eq_zero_of_not_prime x hp, Nat.factorization_eq_zero_of_not_prime y hp]
  decide

/-- The unused site pays at least six toward the gcd product, even with
    no restrictions on its changes in multiplicity. -/
theorem pairMass95 {x y i h : ℕ} (hx : 6≤x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hi : i+h≤2) (hh : h=1 ∨ h=2) :
    3*(Nat.gcd (x+i) (y+i) * Nat.gcd (x+i+h) (y+i+h)) ≤ y-x := by
  let G (j : ℕ) := Nat.gcd (x+j) (y+j)
  obtain ⟨k,hk,he⟩ : ∃ k : ℕ, k≤2 ∧ mass95 x y = G k * (G i * G (i+h)) := by
    rcases (show (i=0 ∧ h=1) ∨ (i=0 ∧ h=2) ∨ (i=1 ∧ h=1) by omega)
      with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨2,by decide,?_⟩
      change G 0 * G 1 * G 2 = G 2 * (G 0 * G 1)
      ring
    · refine ⟨1,by decide,?_⟩
      change G 0 * G 1 * G 2 = G 1 * (G 0 * G 2)
      ring
    · refine ⟨0,by decide,?_⟩
      change G 0 * G 1 * G 2 = G 0 * (G 1 * G 2)
      ring
  have hg : 6 ≤ G k := sixGcd95 (by omega) (by omega) (hs k hk)
  have hm := Nat.le_of_dvd (by omega : 0<2*(y-x)) (massGap95 hxy)
  rw [he] at hm
  have ht := (Nat.mul_le_mul_right (G i * G (i+h)) hg).trans hm
  rw [add_assoc x i h, add_assoc y i h]
  change 3 * (G i * G (i+h)) ≤ y-x
  omega

theorem pairPower95 {x y i h : ℕ} (hx : 6≤x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hi : i+h≤2) (hh : h=1 ∨ h=2)
    (d0 : (x+i)^2*(y+i) ∣ Nat.gcd (x+i) (y+i)^5)
    (d1 : (x+i+h)^2*(y+i+h) ∣ Nat.gcd (x+i+h) (y+i+h)^5) :
    3^5*(x+i)^4 < (y+i)^3 := by
  let a := x+i
  let b := y+i
  let u := Nat.gcd a b
  let v := Nat.gcd (a+h) (b+h)
  have hu : 0 < u := Nat.gcd_pos_of_pos_left b (by unfold a; omega)
  have hv : 0 < v := Nat.gcd_pos_of_pos_left (b+h) (by unfold a; omega)
  have hb : 0 < b := by unfold b; omega
  have hp : a^2*b ≤ u^5 := Nat.le_of_dvd (by positivity) d0
  have hq : (a+h)^2*(b+h) ≤ v^5 := Nat.le_of_dvd (by positivity) d1
  have hr : a^2*b ≤ v^5 := le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right a h) 2) (Nat.le_add_right b h)) hq
  have hmass : 3*(u*v) ≤ y-x := pairMass95 hx hxy hs hi hh
  have hl : 3*(u*v) < b := hmass.trans_lt (by unfold b; omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=b^2)
  calc
    _ = 3^5*((a^2*b)*(a^2*b)) := by unfold a; ring
    _ ≤ 3^5*(u^5*v^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hr)
    _ = (3*(u*v))^5 := by ring
    _ < b^5 := Nat.pow_lt_pow_left hl (by decide)
    _ = _ := by unfold b; ring

/-- Two sites with increases bounded by three and decreases bounded by
    two force a large separation between the triples. -/
theorem pairGap95 {x y i h : ℕ} (hx : 2^27≤x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hi : i+h≤2) (hh : h=1 ∨ h=2)
    (d0 : (x+i)^2*(y+i) ∣ Nat.gcd (x+i) (y+i)^5)
    (d1 : (x+i+h)^2*(y+i+h) ∣ Nat.gcd (x+i+h) (y+i+h)^5) :
    2048*(x+i) < y+i := by
  have hu := pairPower95 (by omega : 6≤x) hxy hs hi hh d0 d1
  apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
  calc
    _ = 2048^3*(x+i)^3 := by ring
    _ ≤ (3^5*(x+i))*(x+i)^3 := Nat.mul_le_mul_right _ (by omega)
    _ = 3^5*(x+i)^4 := by ring
    _ < _ := hu

end Stage95
#print axioms Stage95.pairGap95
