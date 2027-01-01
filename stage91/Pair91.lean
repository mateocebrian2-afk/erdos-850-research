import Product91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/- A two-position polynomial whose expansions avoid division by the shift.
   At h=2 the parity assumption absorbs the common factor 2. -/
private def coeff (x h : ℕ) := 10*x^3 + 15*h*x^2 + 9*h^2*x + 2*h^3

private def form (x y h : ℕ) := x^5*(x+3*h) + h^2*y*coeff x h

private theorem leftDvd {x y e : ℕ} (he : upperPart90 x y ∣ e) : y ∣ e*x^5 := by
  rw [mul_comm]
  exact dvd_trans (Nat.dvd_mul_of_div_dvd (Nat.gcd_dvd_left _ _) he)
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl _))

private theorem formDvd {x y h e : ℕ} (hh : 0 < h) (hh' : h ≤ 2)
    (h2 : h = 2 → 2 ∣ y → 2 ∣ x)
    (h0 : y ∣ e*x^5) (h1 : y+h ∣ e*(x+h)^5) :
    y*(y+h) ∣ e*form x y h := by
  let g := Nat.gcd y (y+h)
  have hg : g ∣ h := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)
  have gx : g ∣ x := by
    rcases (show h=1 ∨ h=2 by omega) with hh1|hh2
    · have hgu : g ∣ 1 := by rw [← hh1]; exact hg
      exact hgu.trans (one_dvd _)
    · have hg2 : g ∣ 2 := by rw [← hh2]; exact hg
      rcases (Nat.dvd_prime Nat.prime_two).mp hg2 with h|h
      · rw [h]; exact one_dvd _
      have gy : g ∣ y := Nat.gcd_dvd_left _ _
      rw [h] at gy ⊢
      exact h2 hh2 gy
  have gh : g ∣ h^2 := hg.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hl : g*y ∣ e*form x y h := by
    rw [form,mul_add]
    apply dvd_add
    · rw [←mul_assoc,mul_comm (e*x^5)]
      exact mul_dvd_mul (dvd_add gx (dvd_mul_of_dvd_right hg 3)) h0
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mul_dvd_mul gh (dvd_refl _)) _) _
  have hr : g*(y+h) ∣ e*form x y h := by
    have H : g*(y+h) ∣ (2*h)*(e*(x+h)^5) := mul_dvd_mul (dvd_mul_of_dvd_right hg 2) h1
    apply (Nat.dvd_add_left H).mp
    rw [show e*form x y h + 2*h*(e*(x+h)^5) =
      x*(e*(x+h)^5) + e*(h^2*(y+h)*coeff x h) by unfold form coeff; ring]
    exact dvd_add (mul_dvd_mul gx h1)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mul_dvd_mul gh (dvd_refl _)) _) _)
  have hgF : g ∣ e*form x y h := (dvd_mul_right _ y).trans hl
  have hm := Nat.lcm_dvd ((Nat.dvd_div_iff_mul_dvd hgF).mpr hl)
    ((Nat.dvd_div_iff_mul_dvd hgF).mpr hr)
  rw [←Nat.gcd_mul_lcm]
  exact (Nat.dvd_div_iff_mul_dvd hgF).mp hm


private theorem formBound (x y h : ℕ) :
    form x y h ≤ ((x+h)^3)^2 + (10*h^2)*y*(x+h)^3 := by
  unfold form coeff
  ring_nf
  omega

private theorem scalar {e M c y : ℕ} (he : 0<e) (_hM : 0<M)
    (hh : y^2 < e*(M^2 + c*y*M)) :
    y < (c+1)*M*e := by
  by_contra! h
  have hy : M ≤ y := by
    refine le_trans ?_ h
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)).trans (Nat.le_mul_of_pos_right _ he)
  have h' := Nat.mul_le_mul_right y h
  linarith only [hh,h',Nat.mul_le_mul_left (e*M) hy]

/-- Every pair with offsets at distance h=1 or h=2 has its own excess bound. -/
theorem pair91 {x y h : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hh : 0 < h) (hh' : h ≤ 2) (h2 : h = 2 → 2 ∣ y → 2 ∣ x) :
    y < (10*h^2+1)*(x+h)^3*(upperPart90 x y * upperPart90 (x+h) (y+h)) := by
  let e := upperPart90 x y * upperPart90 (x+h) (y+h)
  have he : 0 < e := Nat.mul_pos
    (Nat.pos_of_dvd_of_pos (upperDvd91 _ _) hy)
    (Nat.pos_of_dvd_of_pos (upperDvd91 _ _) (by omega))
  have hd := formDvd (e:=e) hh hh' h2
    (leftDvd (dvd_mul_right _ _)) (leftDvd (dvd_mul_left _ _))
  have hf : 0 < form x y h := by unfold form; positivity
  apply scalar he (by positivity)
  have hl := Nat.le_of_dvd (Nat.mul_pos he hf) hd
  refine lt_of_lt_of_le ?_ (hl.trans (Nat.mul_le_mul_left e (formBound x y h)))
  rw [sq]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hy


private theorem allPairs {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h2 : 2 ∣ y → 2 ∣ x) :
    let a := upperPart90 x y
    let b := upperPart90 (x+1) (y+1)
    let c := upperPart90 (x+2) (y+2)
    y < 11*(x+1)^3*(a*b) ∧ y < 41*(x+2)^3*(a*c) ∧ y+1 < 11*(x+2)^3*(b*c) := by
  exact ⟨pair91 hx hy (by decide : 0<1) (by decide) (by omega),
    pair91 hx hy (by decide : 0<2) (by decide) (fun _ => h2),
    pair91 (Nat.succ_pos x) (Nat.succ_pos y) (by decide : 0<1) (by decide) (by omega)⟩

/-- Multiply the three independent bounds. Every excess occurs twice. -/
theorem threePairs91 {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h2 : 2 ∣ y → 2 ∣ x) :
    y^3 < 4961*(x+2)^9 * (excess90 x y)^2 := by
  obtain ⟨h0,h1,h2'⟩ := allPairs hx hy h2
  have h0' := h0.trans_le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left (by omega : x+1 ≤ x+2) 3)))
  rw [excessProduct91 h2]
  have helper {a b c d : ℕ} (ha : 0<a) (hc : 0<c) (hab : a<b) (hcd : c<d) :
      a*c < b*d :=
    (Nat.mul_lt_mul_of_pos_right hab hc).trans (Nat.mul_lt_mul_of_pos_left hcd (ha.trans hab))
  have hl := helper (Nat.mul_pos hy hy) hy (helper hy hy h0' h1)
    ((Nat.lt_succ_self _).trans h2')
  rw [show y^3=y*y*y by ring]
  exact hl.trans_eq (by ring)


theorem primeExcess91 {p x y : ℕ} (hp : Nat.Prime p) (hx : 0<x) (hy : 0<y) :
    p ∣ upperPart90 x y ↔ 5*x.factorization p < y.factorization p := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  rw [hp.dvd_iff_one_le_factorization he.ne',upperPart90,
    Nat.factorization_div (Nat.gcd_dvd_left y (x^5)),
    Nat.factorization_gcd hy.ne' (by positivity),Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
  omega

/-- At sufficiently high ratios two distinct positions carry distinct
    primes whose multiplicities grow by more than five. -/
theorem spread91 {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h2 : 2 ∣ y → 2 ∣ x)
    (hhigh : 41*(x+2)^3 ≤ y) :
    ∃ i j p q : ℕ, i < j ∧ j ≤ 2 ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p ∣ excess90 x y ∧ q ∣ excess90 x y ∧
      5*(x+i).factorization p < (y+i).factorization p ∧
      5*(x+j).factorization q < (y+j).factorization q := by
  obtain ⟨hl,hm,hr⟩ := allPairs hx hy h2
  have hhi : 11*(x+1)^3 ≤ y :=
    (Nat.mul_le_mul (by decide : 11 ≤ 41) (Nat.pow_le_pow_left (by omega) _)).trans hhigh
  have hhi' : 11*(x+2)^3 ≤ y := (Nat.mul_le_mul_right _ (by decide : 11 ≤ 41)).trans hhigh
  let e (i : ℕ) := upperPart90 (x+i) (y+i)
  have he (i : ℕ) (hi : i≤2) : e i ∣ excess90 x y := by
    rw [excessProduct91 h2]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have aux : ∃ i j : ℕ, i < j ∧ j ≤ 2 ∧ e i ≠ 1 ∧ e j ≠ 1 ∧ (e i).Coprime (e j) := by
    by_cases h : e 0 = 1
    · have h' : upperPart90 x y = 1 := h
      rw [h',one_mul] at hl hm
      refine ⟨1,2,by decide,by decide,?_,?_,adjacent91 (x+1) (y+1)⟩
      · intro hh
        rw [show upperPart90 (x+1) (y+1) = 1 from hh,mul_one] at hl
        exact hhi.not_gt hl
      · intro hh
        rw [show upperPart90 (x+2) (y+2) = 1 from hh,mul_one] at hm
        exact hhigh.not_gt hm
    by_cases h1 : e 1 = 1
    · have h' : upperPart90 (x+1) (y+1) = 1 := h1
      rw [h',one_mul] at hr
      refine ⟨0,2,by decide,by decide,h,?_,endpoints91 h2⟩
      intro hh
      rw [show upperPart90 (x+2) (y+2) = 1 from hh,mul_one] at hr
      omega
    exact ⟨0,1,by decide,by decide,h,h1,adjacent91 _ _⟩
  obtain ⟨i,j,hij,hj,hi',hj',hc⟩ := aux
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hi'
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd hj'
  refine ⟨i,j,p,q,hij,hj,hp,hq,?_,hp'.trans (he i (by omega)),hq'.trans (he j hj),
    (primeExcess91 hp (by omega) (by omega)).mp hp',
    (primeExcess91 hq (by omega) (by omega)).mp hq'⟩
  intro heq
  subst q
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hp' hq')

end Stage91
#print axioms Stage91.pair91
#print axioms Stage91.threePairs91
#print axioms Stage91.spread91

