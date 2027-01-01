import Kernel96
import Inter96
import RadicalTest95

/-! A parity certificate depending only on the common difference and
    the exponents at primes of the upper block. -/
namespace Stage96
open Stage95
set_option maxHeartbeats 1600000

def Escape96 (x y p : ℕ) : Prop :=
  p.Prime ∧ p ∣ tail95 x y 1 ∧ ¬ p ∣ y-x

private theorem sameClass {a b c d w : ℕ} (h : represents96 a b w)
    (h' : represents96 c d w) : IsSquare ((a*b)*(c*d)) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := h'
  refine ⟨t*u*w,?_⟩
  rw [←ht,←hu]
  ring

theorem localOdd96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i)
    (hl : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p≤7 → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ 11≤p ∧ (((x+i)*(y+i)).factorization p)%2 = 1 := by
  by_contra hn
  have shape (i : ℕ) (hi : i≤2) : ∃ w ∈ pool96, represents96 (x+i) (y+i) w := by
    apply normalized96 (by omega) (by omega)
    intro p hp h11
    have hh : ¬ (((x+i)*(y+i)).factorization p)%2 = 1 :=
      fun h => hn ⟨i,p,hi,hp,h11,h⟩
    omega
  obtain ⟨a,ma,ha⟩ := shape 0 (by decide)
  obtain ⟨b,mb,hb⟩ := shape 1 (by decide)
  obtain ⟨c,mc,hc⟩ := shape 2 (by decide)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table96 a ma) b mb) c mc
  have ha' : represents96 x y a := ha
  have ht := passesOfSupport96 hl ha' hb hc
  simp only [Bool.or_eq_true,beq_iff_eq,ht,Bool.not_true,Bool.false_eq_true,or_false] at h
  rcases h with (rfl|rfl)|rfl
  · exact distinctClasses96 hx hxy hs 0 1 (by decide) (by decide) (sameClass ha hb)
  · exact distinctClasses96 hx hxy hs 0 2 (by decide) (by decide) (sameClass ha hc)
  exact distinctClasses96 hx hxy hs 1 2 (by decide) (by decide) (sameClass hb hc)

theorem siteEscape96 {x y i p : ℕ} (hxy : x<y) (hi : i≤2) (hp : p.Prime)
    (hd : p∣x+i) (hn : ¬p∣y+i) : Escape96 x y p := by
  have hu : ¬p∣y-x := by
    intro h
    apply hn
    rw [show y+i=x+i+(y-x) by omega]
    exact dvd_add hd h
  have he : part95 (x+i) (y+i) 1 * Nat.gcd (x+i) (y+i) = x+i := by
    unfold part95
    rw [pow_one]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hg : ¬p ∣ Nat.gcd (x+i) (y+i) := fun h => hn (h.trans (Nat.gcd_dvd_right _ _))
  rw [←he] at hd
  have ht := (hp.dvd_mul.mp hd).resolve_right hg
  refine ⟨hp,ht.trans ?_,hu⟩
  unfold tail95
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact dvd_mul_left _ _

/-- Either a small prime has already escaped, or a prime from 11 onward
    has odd total multiplicity at some site. In the latter case the prime
    is shared at that site or it itself is an escape. -/
theorem witness96 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hr : upperRad95 y ∣ y-x) :
    (∃ p : ℕ, p≤7 ∧ Escape96 x y p) ∨
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ 11≤p ∧ (((x+i)*(y+i)).factorization p)%2 = 1 ∧
      (p∣y+i ∨ Escape96 x y p) := by
  have hs := (upperInclusion95 hxy).mpr hr
  by_cases h : ∃ p : ℕ, p≤7 ∧ Escape96 x y p
  · exact Or.inl h
  have hl (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) (h7 : p≤7) :
      p∣x+i ↔ p∣y+i := by
    refine ⟨?_,hs i hi p hp⟩
    intro hd
    by_contra hn
    exact h ⟨p,h7,siteEscape96 hxy hi hp hd hn⟩
  obtain ⟨i,p,hi,hp,hl',ho⟩ := localOdd96 hx hxy hs hl
  refine Or.inr ⟨i,p,hi,hp,hl',ho,?_⟩
  by_cases hd : p∣y+i
  · exact Or.inl hd
  have hdiv := Nat.dvd_of_factorization_pos (show ((x+i)*(y+i)).factorization p ≠ 0 by omega)
  exact Or.inr (siteEscape96 hxy hi hp ((hp.dvd_mul.mp hdiv).resolve_right hd) hd)

end Stage96
