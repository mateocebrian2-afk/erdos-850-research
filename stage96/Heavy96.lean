import Block96
import RiseMultiplier96

/-! The two-adic valuations are unrestricted throughout. -/
namespace Stage96
open Stage95
set_option maxHeartbeats 1500000

def Heavy96 (x y : ℕ) : Prop :=
  ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p≠2 → p∣y+i →
    2*(y-x).factorization p ≤ (y+i).factorization p

theorem matchOfNoEscape96 {x y : ℕ} (hxy : x<y) (hr : upperRad95 y ∣ y-x)
    (hn : ¬∃ p : ℕ, Escape96 x y p) :
    ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i) := by
  intro i hi p hp
  refine ⟨?_,(upperInclusion95 hxy).mpr hr i hi p hp⟩
  intro h
  by_contra hu
  exact hn ⟨p,siteEscape96 hxy hi hp h hu⟩

private theorem scaleVal {a b p : ℕ} (ha : 0<a) (hab : a<b)
    (hp : p.Prime) (hs : p∣a → p∣b) (hu : p∣b → 2*(b-a).factorization p ≤ b.factorization p) :
    2*a.factorization p ≤ b.factorization p := by
  by_cases hd : p∣a
  · have h := hu (hs hd)
    have hpos := hp.factorization_pos_of_dvd (Nat.sub_pos_of_lt hab).ne' (Nat.dvd_sub (hs hd) hd)
    have he := congrArg (fun z : ℕ => z.factorization p) (Nat.gcd_self_sub_right hab.le)
    dsimp only at he
    rw [Nat.factorization_gcd (ha.trans hab).ne' (Nat.sub_pos_of_lt hab).ne',
      Nat.factorization_gcd (ha.trans hab).ne' ha.ne'] at he
    simp only [Finsupp.inf_apply] at he
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  omega

theorem heavyVal96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hu : Heavy96 x y) (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) (h2 : p≠2) :
    2*(x+i).factorization p ≤ (y+i).factorization p := by
  apply scaleVal (by omega) (by omega) hp (hs i hi p hp).mp
  rw [show y+i-(x+i)=y-x by omega]
  exact hu i hi p hp h2

theorem heavyDown96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hu : Heavy96 x y) (p : ℕ) (hp : p.Prime) (hd : p ∣ tail95 x y 1) :
    p=2 := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) : ¬p∣part95 (x+i) (y+i) 1 := by
    intro ht
    have hz := hp.factorization_pos_of_dvd (partPos95 (show 0<x+i by omega) _ _).ne' ht
    unfold part95 at hz
    rw [pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (by omega) (by omega)] at hz
    simp only [Finsupp.tsub_apply,Finsupp.inf_apply] at hz
    have := heavyVal96 hx hxy hs hu i hi p hp hn
    omega
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact H 0 (by decide) h
    exact H 1 (by decide) h
  exact H 2 (by decide) h

theorem heavyOdd96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hu : Heavy96 x y) (i : ℕ) (hi : i≤2) (ho : ¬2∣x+i) :
    (x+i)^2 ∣ y+i := by
  apply (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mp
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases h : p=2
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd ho]
      omega
    exact heavyVal96 hx hxy hs hu i hi p hp h
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  omega

theorem riseOfSquare96 {x y i j : ℕ}
    (h : (x+i)^2 ∣ y+i) (hj : 0<j) : x+i ∣ risePart96 x y i j := by
  have hd := (dvd_pow_self (x+i) (by decide : 2≠0)).trans h
  unfold risePart96 part95
  rw [pow_one,Nat.gcd_eq_right hd]
  apply Nat.dvd_gcd
  · apply Nat.dvd_div_of_mul_dvd
    rwa [←pow_two]
  have hv := Nat.dvd_sub hd (dvd_refl (x+i))
  rw [Nat.add_sub_add_right] at hv
  exact hv.trans (dvd_pow_self _ hj.ne')

theorem oddScale96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hu : Heavy96 x y) (ho : ¬2∣x) : scale96 x y ≤ x+1 := by
  have H (i : ℕ) (hi : i≤2) (h : ¬2∣x+i) : part95 (x+i) (y+i) 1 = 1 := by
    have d := heavyOdd96 hx hxy hs hu i hi h
    unfold part95
    rw [pow_one,Nat.gcd_eq_left ((dvd_pow_self _ (by decide : 2≠0)).trans d),Nat.div_self (by omega)]
  have he : x.Coprime 2 := Nat.coprime_two_right.mpr
      (Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact ho))
  have h0 : part95 x y 1 = 1 := H 0 (by decide) ho
  unfold scale96 edge96 tail95
  rw [he.gcd_eq_one,one_mul,h0,H 2 (by decide) (by omega),one_mul,mul_one]
  exact Nat.div_le_self _ _

theorem oddThreshold96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ho : ¬2∣x)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hu : Heavy96 x y) :
    x*(x+2) ≤ x+1+2*reducedStep96 x y m := by
  have ha := heavyOdd96 hx hxy hs hu 0 (by decide) ho
  have hb := heavyOdd96 hx hxy hs hu 2 (by decide) (by omega)
  have hc := (riseCongruences96 hx hxy (scaleEq96 hx hxy hm)).1
  have hd : x*(x+2) ∣ scale96 x y + 2*reducedStep96 x y m :=
    (mul_dvd_mul (riseOfSquare96 ha (by decide : 0<1))
      (riseOfSquare96 hb (by decide : 0<1))).trans hc
  have hs0 : 0<scale96 x y := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (tailPos95 hx _ _)
  have ht := Nat.le_of_dvd (show 0<scale96 x y+2*reducedStep96 x y m by omega) hd
  have he' := oddScale96 hx hxy hs hu ho
  omega

end Stage96
