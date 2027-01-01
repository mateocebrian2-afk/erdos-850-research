import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic

/- A two-position obstruction, independent of all the earlier stages. -/
namespace Stage94
set_option maxHeartbeats 1300000

/-- At each prime the exponent of this quotient is max(s-3r, 0). -/
def cubeExcess94 (a b : ℕ) := b / Nat.gcd b (a^3)

private def pairForm (a b h : ℤ) : ℤ :=
  6*a^5*b - a^6 + 15*a^4*b*h + 20*a^3*b*h^2 - 15*a^2*b^2*h^2 +
    18*a*b^3*h^2 + 12*a*b^2*h^3 + 9*b^3*h^3 + 8*b^2*h^4

private theorem symmetry (a b h : ℤ) :
    pairForm (a+h) (b+h) (-h) = pairForm a b h := by
  unfold pairForm
  ring

private theorem localPair {a b e : ℤ} (h : ℤ) (hd : b ∣ e*a^3) :
    b^2 ∣ e^2*pairForm a b h := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨-k^2 + e*k*(6*a^2+15*a*h+20*h^2) +
    e^2*(-15*a^2*h^2 + 18*a*b*h^2 + 12*a*h^3 + 9*b*h^3 + 8*h^4), ?_⟩
  calc
    _ = -(e*a^3)^2 + e*(e*a^3)*b*(6*a^2+15*a*h+20*h^2) +
        e^2*b^2*(-15*a^2*h^2 + 18*a*b*h^2 + 12*a*h^3 + 9*b*h^3 + 8*h^4) := by
      unfold pairForm
      ring
    _ = _ := by rw [hk]; ring

private theorem joinPair {a b e : ℕ} (h : ℕ) (d0 : b ∣ e*a^3)
    (d1 : b+h ∣ e*(a+h)^3) :
    (b:ℤ)^2*(b+h)^2 ∣ (h:ℤ)^2*(e^2*pairForm a b h) := by
  have t0 := localPair (a:=a) (b:=b) (e:=e) h (by exact_mod_cast d0)
  have t1 := localPair (a:=(a:ℤ)+h) (b:=(b:ℤ)+h) (e:=e) (-h) (by exact_mod_cast d1)
  rw [symmetry] at t1
  have d : Nat.gcd b (b+h) ∣ h :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left b (b+h))).mp (Nat.gcd_dvd_right b (b+h))
  have g : Nat.gcd (b^2) ((b+h)^2) ∣ h^2 := by
    rw [Nat.pow_gcd_pow]
    exact pow_dvd_pow_of_dvd d 2
  let f := (e:ℤ)^2*pairForm a b h
  have u : b^2 ∣ f.natAbs := by simpa [f] using Int.natAbs_dvd_natAbs.mpr t0
  have v : (b+h)^2 ∣ f.natAbs := by
    have d : (((b+h:ℕ):ℤ))^2 ∣ f := by push_cast; exact t1
    simpa using Int.natAbs_dvd_natAbs.mpr d
  have w : b^2*(b+h)^2 ∣ h^2*f.natAbs := by
    rw [← Nat.gcd_mul_lcm]
    exact mul_dvd_mul g (Nat.lcm_dvd u v)
  have z : ((b^2*(b+h)^2 : ℕ):ℤ) ∣ (h:ℤ)^2*f := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact w
  push_cast at z
  exact z

private theorem pairBounds {a b h : ℤ} (ha : 72 ≤ a) (hb : a ≤ b) (hh : h=1 ∨ h=2) :
    0 < pairForm a b h ∧ pairForm a b h < b*(7*a^5+73*a*b^2) := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hh0 : 0 < h := by omega
  have hab : 0 ≤ b-a := by omega
  unfold pairForm
  constructor
  · rw [show 6*a^5*b - a^6 + 15*a^4*b*h + 20*a^3*b*h^2 - 15*a^2*b^2*h^2 + 18*a*b^3*h^2 =
        5*a^6 + 6*a^5*(b-a) + 15*a^4*b*h + 20*a^3*b*h^2 + 3*a*b^2*h^2*(a+6*(b-a)) by ring]
    positivity
  · have H0 : 0 ≤ a^2-15*a*h-20*h^2 := by
      rcases hh with rfl|rfl <;> nlinarith
    have H1 : 0 ≤ a-9*h^3 := by
      rcases hh with rfl|rfl <;> nlinarith
    have H2 : 0 ≤ 15*a^2-12*a*h-8*h^2 := by
      rcases hh with rfl|rfl <;> nlinarith
    have H3 : 0 ≤ 4-h^2 := by
      rcases hh with rfl|rfl <;> decide
    apply sub_pos.mp
    calc
      _ = a^6 + a^3*b*(a^2-15*a*h-20*h^2) + b^3*(a-9*h^3) +
          b^2*h^2*(15*a^2-12*a*h-8*h^2) + 18*a*b^3*(4-h^2) := by ring
      _ > 0 := by positivity

/-- Both local divisibilities can be charged to a single multiplier. -/
theorem pairHeight94 {a b h e : ℕ} (ha : 72 ≤ a) (hb : a ≤ b) (hh : h=1 ∨ h=2)
    (he : 0 < e) (d0 : b ∣ e*a^3) (d1 : b+h ∣ e*(a+h)^3) :
    b^3 < h^2*e^2*(7*a^5+73*a*b^2) := by
  have hb0 : (0:ℤ) < b := by omega
  have hh0 : (0:ℤ) < h := by omega
  have he0 : (0:ℤ) < e := by omega
  have ⟨hp,hu⟩ := pairBounds (a:=a) (b:=b) (h:=h) (by omega) (by omega) (by omega)
  have hj := Int.le_of_dvd (by positivity) (joinPair h d0 d1)
  have H : (b:ℤ)^3 < (h:ℤ)^2*e^2*(7*(a:ℤ)^5+73*a*b^2) := by
    apply lt_of_mul_lt_mul_left _ hb0.le
    calc
      _ = (b:ℤ)^2*b^2 := by ring
      _ ≤ (b:ℤ)^2*(b+h)^2 := by nlinarith [show 0 ≤ 2*(b:ℤ)^3*h+b^2*h^2 by positivity]
      _ ≤ _ := hj
      _ < (h:ℤ)^2*(e^2*(b*(7*(a:ℤ)^5+73*a*b^2))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hu (by positivity)) (by positivity)
      _ = _ := by ring
  exact_mod_cast H

private theorem cubeDiv {a b e : ℕ} (H : cubeExcess94 a b ∣ e) :
    b ∣ e*a^3 := by
  rw [mul_comm]
  exact (Nat.dvd_mul_of_div_dvd (Nat.gcd_dvd_left _ _) H).trans
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl _))

private theorem cubePos (a : ℕ) {b : ℕ} (hb : 0 < b) : 0 < cubeExcess94 a b :=
  Nat.div_pos (Nat.gcd_le_left _ hb) (Nat.gcd_pos_of_pos_left _ hb)

/-- Either side of the square, paying only the cubic excesses at these two
    positions. No hypothesis that the prime supports agree is needed. -/
theorem pairExcess94 {a b h : ℕ} (ha : 72 ≤ a) (hb : a ≤ b) (hh : h=1 ∨ h=2) :
    let E := cubeExcess94 a b * cubeExcess94 (a+h) (b+h)
    (a^2 ≤ b → b < 80*h^2*E^2*a) ∧ (b ≤ a^2 → b^3 < 80*h^2*E^2*a^5) := by
  let E := cubeExcess94 a b * cubeExcess94 (a+h) (b+h)
  have he : 0 < E := Nat.mul_pos (cubePos _ (by omega)) (cubePos _ (by omega))
  have H := pairHeight94 ha hb hh he (cubeDiv (dvd_mul_right _ _)) (cubeDiv (dvd_mul_left _ _))
  constructor
  · intro hY
    have hu : a^5 ≤ a*b^2 := by
      rw [show a^5=a*(a^2)^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY _)
    apply Nat.lt_of_mul_lt_mul_right (a:=b^2)
    calc
      _ = b^3 := by ring
      _ < _ := H
      _ ≤ h^2*E^2*(7*(a*b^2)+73*a*b^2) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
      _ = 80*h^2*E^2*a*b^2 := by ring
  · intro hY
    have hu : a*b^2 ≤ a^5 := by
      rw [show a^5=a*(a^2)^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY _)
    calc
      _ < _ := H
      _ = h^2*E^2*(7*a^5+73*(a*b^2)) := by ring
      _ ≤ h^2*E^2*(7*a^5+73*a^5) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _)
      _ = 80*h^2*E^2*a^5 := by ring

/-- At these heights two positions cannot both divide the corresponding cubes. -/
theorem pairObstruction94 {a b h : ℕ} (ha : 320 ≤ a) (hb : a ≤ b) (hh : h=1 ∨ h=2)
    (hY : 320*a^5 ≤ b^3) (d0 : b ∣ a^3) (d1 : b+h ∣ (a+h)^3) : False := by
  have H := pairHeight94 (a:=a) (by omega) hb hh (by decide : 0<1)
    (by simpa using d0) (by simpa using d1)
  have h2 : h^2 ≤ 4 := by rcases hh with rfl|rfl <;> decide
  have H1 : 320*a ≤ b := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ = 320*a^3*320^2 := by ring
      _ ≤ 320*a^3*a^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)
      _ = 320*a^5 := by ring
      _ ≤ _ := hY
  have H2 := Nat.mul_le_mul_right (b^2) H1
  have H3 := H.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  linarith only [H3,hY,H2]

private theorem atPosition {x y i : ℕ} (hx : 320 ≤ x) (hxy : x < y)
    (hY : 320*(x+1)^5 ≤ (y+1)^3) (hi : i ≤ 1) : 320*(x+i)^5 ≤ (y+i)^3 := by
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · simp only [add_zero]
    have hr : x*(y+1) ≤ (x+1)*y := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0<(x+1)^3 by positivity)
    calc
      _ = 320*x^3*(x+1)^3*x^2 := by ring
      _ ≤ 320*x^3*(x+1)^3*(x+1)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = x^3*(320*(x+1)^5) := by ring
      _ ≤ x^3*(y+1)^3 := Nat.mul_le_mul_left _ hY
      _ = (x*(y+1))^3 := by ring
      _ ≤ ((x+1)*y)^3 := Nat.pow_le_pow_left hr 3
      _ = _ := by ring
  · exact hY

private theorem witness {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ p : ℕ, p.Prime → (p∣a ↔ p∣b)) (h : ¬ b ∣ a^3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 3*a.factorization p < b.factorization p := by
  by_contra hn
  apply h
  apply (Nat.factorization_le_iff_dvd hb.ne' (by positivity)).mp
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_contra! h
  have hp : p.Prime := by
    by_contra hp
    rw [Nat.factorization_eq_zero_of_not_prime b hp] at h
    omega
  exact hn ⟨p,hp,(hs p hp).mpr (Nat.dvd_of_factorization_pos (by omega)),h⟩

/-- A rise at a different position is forced even after discarding any one of
    the three positions. Applies below the square as well as above it. -/
theorem anotherRise94 {x y : ℕ} (hx : 320 ≤ x) (hxy : x < y)
    (hY : 320*(x+1)^5 ≤ (y+1)^3)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) (k : ℕ) :
    ∃ i p : ℕ, i≤2 ∧ i≠k ∧ p.Prime ∧ p ∣ x+i ∧
      3*(x+i).factorization p < (y+i).factorization p := by
  have step (i : ℕ) (hi : i ≤ 2) (hk : i ≠ k) (hd : ¬ y+i ∣ (x+i)^3) :
      ∃ j p : ℕ, j≤2 ∧ j≠k ∧ p.Prime ∧ p ∣ x+j ∧
        3*(x+j).factorization p < (y+j).factorization p := by
    obtain ⟨p,hp,hdp,hp'⟩ := witness (by omega : 0<x+i) (by omega : 0<y+i) (hs i hi) hd
    exact ⟨i,p,hi,hk,hp,hdp,hp'⟩
  have hp : ∃ i h : ℕ, i ≤ 1 ∧ (h=1 ∨ h=2) ∧ i+h ≤ 2 ∧ i≠k ∧ i+h≠k := by
    rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with H|H|H
    · exact ⟨1,1,by omega⟩
    · exact ⟨0,2,by omega⟩
    · exact ⟨0,1,by omega⟩
  obtain ⟨i,h,hi,hh,hj,hk,hk'⟩ := hp
  by_cases d0 : y+i ∣ (x+i)^3
  · apply step (i+h) hj hk'
    rw [←add_assoc, ←add_assoc]
    exact pairObstruction94 (by omega : 320 ≤ x+i) (by omega) hh (atPosition hx hxy hY hi) d0
  exact step i (by omega) hk d0

/-- Two distinct primes at two distinct positions exceed three times their
    earlier multiplicities, with no upper bound on the other increases. -/
theorem twoRises94 {x y : ℕ} (hx : 320 ≤ x) (hxy : x < y)
    (hY : 320*(x+1)^5 ≤ (y+1)^3)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ p.Prime ∧ q.Prime ∧
      p ∣ x+i ∧ q ∣ x+j ∧ 3*(x+i).factorization p < (y+i).factorization p ∧
      3*(x+j).factorization q < (y+j).factorization q := by
  obtain ⟨i,p,hi,_,hp,hd,hr⟩ := anotherRise94 hx hxy hY hs 3
  obtain ⟨j,q,hj,hji,hq,he,ht⟩ := anotherRise94 hx hxy hY hs i
  refine ⟨i,j,p,q,hi,hj,Ne.symm hji,?_,hp,hq,hd,he,hr,ht⟩
  intro hpq
  subst q
  have ha := hp.factorization_pos_of_dvd (by omega : x+i ≠ 0) hd
  have hb := hp.factorization_pos_of_dvd (by omega : x+j ≠ 0) he
  have u := (hp.pow_dvd_iff_le_factorization (by omega : y+i ≠ 0)).mpr (by omega : 4 ≤ (y+i).factorization p)
  have v := (hp.pow_dvd_iff_le_factorization (by omega : y+j ≠ 0)).mpr (by omega : 4 ≤ (y+j).factorization p)
  have l := Nat.pow_le_pow_left hp.two_le 4
  rcases lt_or_gt_of_ne hji with H|H
  · have := Nat.le_of_dvd (by omega : 0 < y+i-(y+j)) (Nat.dvd_sub u v)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < y+j-(y+i)) (Nat.dvd_sub v u)
    omega

end Stage94
#print axioms Stage94.pairHeight94
#print axioms Stage94.pairExcess94
#print axioms Stage94.pairObstruction94
#print axioms Stage94.anotherRise94
#print axioms Stage94.twoRises94
