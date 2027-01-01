import Forms95
import PairRise94

/-! The second auxiliary form controls the upper part of the window,
    using the two-site height inequality of Stage 94. -/
namespace Stage95
set_option maxHeartbeats 1500000

private theorem squeezeJ {a b h L : ℕ} (hL : 1 ≤ L) (ha : 2^27*L^8 ≤ a)
    (hb : 2048*L^2*a < b) (hh : h=1 ∨ h=2)
    (d0 : b ∣ L*a^3) (d1 : b+h ∣ L*(a+h)^3) :
    128*L*b ≤ a^2 := by
  have h8 : 1 ≤ L^8 := Nat.one_le_pow _ _ hL
  have h2 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hab : a ≤ b := by
    have := Nat.mul_le_mul_right a h2
    rw [mul_assoc] at hb
    omega
  have ht := Stage94.pairHeight94 (by omega : 72≤a) hab hh hL d0 d1
  have h4 : h^2 ≤ 4 := by rcases hh with rfl|rfl <;> decide
  have hup := ht.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (L^2) h4))
  have hs : b^3 < 33*L^2*a^5 := by
    linarith only [hup,Nat.mul_le_mul_right (b^2) hb.le, Nat.zero_le (L^2*a^5)]
  have ha5 := (Nat.mul_le_mul_left (2^27) (Nat.pow_le_pow_right hL (by decide : 5≤8))).trans ha
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = 128^3*L^3*b^3 := by ring
    _ ≤ 128^3*L^3*(33*L^2*a^5) := Nat.mul_le_mul_left _ hs.le
    _ = (128^3*33*L^5)*a^5 := by ring
    _ ≤ a*a^5 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem windowJ {a b h L : ℤ} (hL : 1 ≤ L) (ha : 72 ≤ a)
    (hb : 8*a < b) (hu : 256*L*a^3 ≤ b^2) (hh : h=1 ∨ h=2)
    (hs : 128*L*b ≤ a^2) :
    0 < j95 a b h ∧ 8*L*j95 a b h < a^2*b^2 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hL0 : 0 < L := by omega
  have hsq : 48*a^2 ≤ b^2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right hsq hb0.le
  have h1 := mul_le_mul_of_nonneg_right (show 1≤a by omega) (show 0 ≤ a*b by positivity)
  have h10 := mul_lt_mul_of_pos_right (show 10<a by omega) (show 0<a^4 by positivity)
  have h3 := mul_lt_mul_of_pos_right (show 3*a<b by omega) (show 0<b^2 by positivity)
  have hlow : 0 < j95 a b h := by
    unfold j95
    rcases hh with rfl|rfl <;>
      linarith only [h3,show 0<a^5 by positivity, show 0<a^4 by positivity,
        show 0<a^2*b by positivity, show 0<a*b by positivity]
  have hhigh : j95 a b h < 3*a^5 + 13*b^3 := by
    unfold j95
    rcases hh with rfl|rfl <;>
      linarith only [hp,h1,h10,show 0<a^4 by positivity,show 0<b^3 by positivity,
        show 0<a^2*b by positivity,show 0<a*b by positivity,show 0<a*b^2 by positivity]
  refine ⟨hlow,?_⟩
  have hm := mul_lt_mul_of_pos_left hhigh (show 0<8*L by positivity)
  have hn := mul_le_mul_of_nonneg_right hu (sq_nonneg a)
  have ho := mul_le_mul_of_nonneg_right hs (sq_nonneg b)
  linarith only [hm,hn,ho,show 0<a^2*b^2 by positivity]

theorem sizeJ95 {a b h L : ℕ} (hL : 1 ≤ L) (ha : 2^27*L^8 ≤ a)
    (hb : 2048*L^2*a < b) (hu : 256*L*a^3 ≤ b^2) (hh : h=1 ∨ h=2)
    (d0 : b ∣ L*a^3) (d1 : b+h ∣ L*(a+h)^3) :
    0 < j95 a b h ∧ 8*(L:ℤ)*j95 a b h < (a:ℤ)^2*b^2 := by
  have hs := squeezeJ hL ha hb hh d0 d1
  have h8 : 1 ≤ L^8 := Nat.one_le_pow _ _ hL
  have h2 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hab : 8*a < b := by
    have := Nat.mul_le_mul_right a h2
    rw [mul_assoc] at hb
    omega
  exact windowJ (by exact_mod_cast hL) (by omega) (by exact_mod_cast hab)
    (by exact_mod_cast hu) (by omega) (by exact_mod_cast hs)

end Stage95
#print axioms Stage95.sizeJ95
