import Lift105

/-! Cancel the full cubic factors before imposing congruences on a rise. -/
namespace Stage105
open Stage95 Stage96 Stage104
set_option maxHeartbeats 1400000

def common105 (x y i : ℕ) := (y+i).gcd ((x+i)^3)
def product105 (x y : ℕ) := common105 x y 0 * common105 x y 1 * common105 x y 2

theorem productEq105 (x y : ℕ) : tail95 y x 3 * product105 x y = block95 y := by
  have hh (i : ℕ) : part95 (y+i) (x+i) 3 * common105 x y i = y+i :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he := hh 0
  simp only [Nat.add_zero] at he
  unfold tail95 product105 block95
  rw [mul_mul_mul_comm,mul_mul_mul_comm (part95 y x 3),he,hh 1,hh 2]

theorem reduced105 {x y c : ℕ} (hy : 0<y)
    (hc : block95 y*c=edge96 x * tail95 y x 3 * form105 (x+1) (y+1)) :
    product105 x y * c = edge96 x * form105 (x+1) (y+1) := by
  apply Nat.mul_left_cancel (tailPos95 hy x 3)
  rw [←mul_assoc,productEq105,hc]
  ring

theorem cancel105 {a b h W E T c : ℕ} (hb : 0<b)
    (hd : b.gcd (a^3) ∣ T) (he : T*c=E*(a^3*h+b*W))
    (h5 : (part95 b a 3).gcd h ∣ 5) : (part95 b a 3).gcd c ∣ E*5 := by
  let G := b.gcd (a^3)
  let e := part95 b a 3
  let g := e.gcd c
  have hp : 0<G := Nat.gcd_pos_of_pos_left _ hb
  have hg : g∣e := Nat.gcd_dvd_left _ _
  have hb' : e*G=b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ha' : a^3/G*G=a^3 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h1 : g*G ∣ T*c := by
    rw [mul_comm T]
    exact mul_dvd_mul (Nat.gcd_dvd_right _ _) hd
  rw [he,mul_add] at h1
  have h2 : g*G∣E*(a^3*h) := (Nat.dvd_add_left (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left ((mul_dvd_mul hg (dvd_refl G)).trans (dvd_of_eq hb')) W) E)).mp h1
  have hh : g∣(a^3/G)*(E*h) := by
    apply Nat.dvd_of_mul_dvd_mul_right hp
    rw [mul_right_comm,ha']
    convert h2 using 1
    ring
  have hp' : e.Coprime (a^3/G) := Nat.coprime_div_gcd_div_gcd hp
  have hv := (hp'.of_dvd_left hg).dvd_of_dvd_mul_left hh
  exact (Nat.dvd_gcd hg hv).trans ((Nat.gcd_mul_right_dvd_mul_gcd e E h).trans
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) h5))

end Stage105
