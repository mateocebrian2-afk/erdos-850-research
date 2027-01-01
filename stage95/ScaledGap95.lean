import PairGap95

/-! A two-site height separation that pays for excesses above both caps. -/
namespace Stage95
set_option maxHeartbeats 1500000

def charge95 (a b : ℕ) := part95 a b 2 * part95 b a 3

theorem chargePos95 {a b : ℕ} (ha : 0<a) (hb : 0<b) : 0 < charge95 a b :=
  Nat.mul_pos (partPos95 ha _ _) (partPos95 hb _ _)

private theorem localCharge {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    a^2*b ≤ Nat.gcd a b ^ 5 * charge95 a b ^ 2 := by
  have hh := partPos95 ha b 2
  have hv := partPos95 hb a 3
  have hg := Nat.gcd_pos_of_pos_left b ha
  have d : a^2*b ∣ Nat.gcd a b ^ 5 * part95 a b 2 ^ 2 * part95 b a 3 := by
    have d' := localGap95 ha hb 1 2
    simp only [pow_one] at d'
    exact (dvd_mul_right _ _).trans d'
  apply (Nat.le_of_dvd (by positivity) d).trans
  unfold charge95
  rw [mul_pow,←mul_assoc]
  exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hv (by decide : 1≤2))

/-- The gap at any pair of sites with total charge L.
    The unused site contributes at least six to the product of the gcds. -/
theorem scaledPower95 {x y i h L : ℕ} (hx : 6≤x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hi : i+h≤2) (hh : h=1 ∨ h=2)
    (hL : L = charge95 (x+i) (y+i) * charge95 (x+i+h) (y+i+h)) :
    3^5*(x+i)^4 < (y+i)^3*L^2 := by
  let a := x+i
  let b := y+i
  let u := Nat.gcd a b
  let v := Nat.gcd (a+h) (b+h)
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have hp : a^2*b ≤ u^5 * charge95 a b ^ 2 := localCharge ha hb
  have hq : (a+h)^2*(b+h) ≤ v^5 * charge95 (a+h) (b+h) ^ 2 := localCharge (by omega) (by omega)
  have hr : a^2*b ≤ v^5 * charge95 (a+h) (b+h) ^ 2 := le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right a h) 2) (Nat.le_add_right b h)) hq
  have hmass : 3*(u*v) ≤ y-x := pairMass95 hx hxy hs hi hh
  have hl : 3*(u*v) < b := hmass.trans_lt (by unfold b; omega)
  have hl0 : 0<L := by
    rw [hL]
    exact Nat.mul_pos (chargePos95 ha hb) (chargePos95 (by omega) (by omega))
  apply Nat.lt_of_mul_lt_mul_right (a:=b^2)
  calc
    _ = 3^5*((a^2*b)*(a^2*b)) := by unfold a; ring
    _ ≤ 3^5*((u^5 * charge95 a b ^ 2)*(v^5 * charge95 (a+h) (b+h) ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hr)
    _ = (3*(u*v))^5*L^2 := by rw [hL]; unfold a b; ring
    _ < b^5*L^2 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hl (by decide)) (by positivity)
    _ = _ := by unfold b; ring

theorem scaledGap95 {x y i h L : ℕ} (hx : 2^27*L^8 ≤ x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hi : i+h≤2) (hh : h=1 ∨ h=2)
    (hL : L = charge95 (x+i) (y+i) * charge95 (x+i+h) (y+i+h)) :
    2048*L^2*(x+i) < y+i := by
  by_cases hz : L=0
  · rw [hz]; simp; omega
  have hp : 0<L^8 := pow_pos (by omega) _
  have hu := scaledPower95 (by omega : 6≤x) hxy hs hi hh hL
  apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
  apply Nat.lt_of_mul_lt_mul_right (a:=L^2)
  calc
    _ = (2048^3*L^8)*(x+i)^3 := by ring
    _ ≤ (3^5*(x+i))*(x+i)^3 := Nat.mul_le_mul_right _ (by omega)
    _ = 3^5*(x+i)^4 := by ring
    _ < _ := hu

end Stage95
#print axioms Stage95.scaledGap95
