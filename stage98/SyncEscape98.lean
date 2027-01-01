import SyncThird98
import Odd96

/-! Exact test using a single color per trial. All the trial moduli and
bounds are computed from the upper start y and the prescribed gap divisor F.
Only the values of e on the selected primes of y, y+1, y+2 are read. -/
namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

def lowerCheck98 (x y F : ℕ) : Prop :=
  0<x ∧ x<y ∧ F∣y-x ∧ ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣x+i → p∣y+i

/-- v is a solution of three linear congruences, reduced modulo the
product of their moduli. A successful trial also verifies the lower block. -/
def colorTrial98 (y F : ℕ) (color : ℕ → ℕ) : Prop :=
  ∃ j : ℕ, j≤2 ∧ ∃ e : ℕ → ℕ → ℕ,
    (∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → e i p ≤ Nat.log p (top97 F (y+i)-1)) ∧
    let c := slice98 y color j e
    ∃ v : ℕ, v<size98 c ∧ rows98 y F v c ∧
      lowerCheck98 ((y-F*v) % (F*size98 c)) y F

theorem reducedRows98 {y F u : ℕ} {c : ℕ → ℕ} (h : rows98 y F u c) :
    rows98 y F (u%size98 c) c := by
  intro i hi
  have hd : c i ∣ size98 c := by
    unfold size98
    interval_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have he : u%size98 c ≡ u [MOD c i] := Nat.mod_mod_of_dvd _ hd
  exact (he.mul_left _).trans (h i hi)

theorem colorTrialIff98 {y F : ℕ} (hf : 2∣F) (color : ℕ → ℕ) (hc : ∀ p : ℕ, color p≤2) :
    colorTrial98 y F color ↔ ∃ x : ℕ, lowerCheck98 x y F := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,h⟩
    exact ⟨_,h⟩
  rintro ⟨x,hx,hxy,⟨u,hu⟩,hs⟩
  obtain ⟨j,hj,e,he,hr,hl,hrc⟩ := thirds98 hx hxy hu hf hs color hc
  have hpos := Nat.pos_of_mul_pos_left (hx.trans hl)
  refine ⟨j,hj,e,he,_,Nat.mod_lt u hpos,reducedRows98 hr,?_⟩
  rw [← hrc u hr]
  exact ⟨hx,hxy,⟨u,hu⟩,hs⟩

/-- Rejection certifies an escaping prime for every lower start with
the specified gap divisor, without a height bound on y. -/
theorem colorEscape98 {x y F : ℕ} (hx : 0<x) (hxy : x<y)
    (hf : 2∣F) (hd : F∣y-x) (color : ℕ → ℕ) (hc : ∀ p : ℕ, color p≤2)
    (hn : ¬colorTrial98 y F color) : ∃ p : ℕ, Escape96 x y p := by
  by_contra h
  apply hn
  apply (colorTrialIff98 hf color hc).mpr
  refine ⟨x,hx,hxy,hd,?_⟩
  intro i hi p hp hp'
  by_contra hn'
  exact h ⟨p,siteEscape96 hxy hi hp hp' hn'⟩

private theorem radicalEven {y : ℕ} (hy : 0<y) : 2∣upperRad95 y := by
  have hd : 2∣y*(y+1)*(y+2) := by
    rcases (by omega : 2 ∣ y ∨ 2 ∣ y+1) with h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  exact Finset.dvd_prod_of_mem id
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,by positivity⟩)

/-- At the radical step, acceptance is existence of a genuine match. -/
theorem colorMatch98 {y : ℕ} (hy : 0<y) (color : ℕ → ℕ) (hc : ∀ p : ℕ, color p≤2) :
    colorTrial98 y (upperRad95 y) color ↔
      ∃ x : ℕ, 0<x ∧ x<y ∧
        ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i) := by
  rw [colorTrialIff98 (radicalEven hy) color hc]
  constructor
  · rintro ⟨x,hx,hxy,hd,hs⟩
    exact ⟨x,hx,hxy,fun i hi p hp =>
      ⟨hs i hi p hp,(upperInclusion95 hxy).mpr hd i hi p hp⟩⟩
  rintro ⟨x,hx,hxy,hs⟩
  exact ⟨x,hx,hxy,((radicalTest95 hx hxy).mp hs).1,fun i hi p hp => (hs i hi p hp).mp⟩

theorem colorRejection98 {y : ℕ} (hy : 0<y) (color : ℕ → ℕ) (hc : ∀ p : ℕ, color p≤2) :
    ¬colorTrial98 y (upperRad95 y) color ↔
      ∀ x : ℕ, 0<x → x<y → upperRad95 y ∣ y-x → ∃ p : ℕ, Escape96 x y p := by
  constructor
  · exact fun hn _ hx hxy hd => colorEscape98 hx hxy (radicalEven hy) hd color hc hn
  intro h he
  obtain ⟨x,hx,hxy,hs⟩ := (colorMatch98 hy color hc).mp he
  obtain ⟨hr,hd⟩ := (radicalTest95 hx hxy).mp hs
  obtain ⟨p,hp,hpd,hn⟩ := h x hx hxy hr
  exact hn (hp.dvd_of_dvd_pow (hpd.trans hd))

end Stage98
