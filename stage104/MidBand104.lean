import PowerBand104
import AllCost104

/-! The interval begins between one third and one half.
The denominator and the upper cubic excess obey a joint bound. -/
namespace Stage104
open Stage95 Stage96 Stage98
set_option maxHeartbeats 1300000

theorem midBand104 {x y m n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hn : 0<n) (hr : 2*n ≤ r) (ht : r≤3*n)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    (tail95 x y 1)^2 * tail95 y x 3 ≤ 64*(y+1) ∧ (tail95 y x 3)^7 ≤ (y+1)^3 := by
  let D := tail95 x y 1
  let H := Nat.gcd D (y-x)
  let S := tail95 y x 3
  have hp : 0<H := Nat.gcd_pos_of_pos_left _ (tailPos95 hx y 1)
  have hq : 0<S := tailPos95 (hx.trans hxy) x 3
  obtain ⟨hl,hu⟩ := tailsBand104 hx hxy hr hs hb
  have he : S^(3*r+n) ≤ ((y+1)^3)^n :=
    hu.trans (Nat.pow_le_pow_left (by unfold block95; nlinarith) n)
  have hk : S^r ≤ (y+1)^n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    rw [←pow_mul,mul_comm r,←pow_mul,mul_comm n,pow_mul (y+1)]
    exact (Nat.pow_le_pow_right hq (by omega : 3*r≤3*r+n)).trans he
  have hc : D^n ≤ H^(r-n) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp n)
    rw [←pow_add,Nat.sub_add_cancel (by omega : n≤r)]
    exact hl
  have hh : H^2 ≤ 8*S := (allCost104 hx hxy hm).le
  constructor
  · apply (Nat.pow_le_pow_iff_left hn.ne').mp
    change (D^2*S)^n ≤ (64*(y+1))^n
    calc
      _ = (D^n)^2*S^n := by rw [mul_pow,←pow_mul,mul_comm 2,pow_mul]
      _ ≤ (H^(r-n))^2*S^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
      _ = (H^2)^(r-n)*S^n := by rw [←pow_mul,mul_comm _ 2,pow_mul]
      _ ≤ (8*S)^(r-n)*S^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
      _ = 8^(r-n)*S^r := by rw [mul_pow,mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : n≤r)]
      _ ≤ 8^(2*n)*(y+1)^n := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hk
      _ = _ := by rw [pow_mul,mul_pow,show (8:ℕ)^2=64 by decide]
  apply (Nat.pow_le_pow_iff_left hn.ne').mp
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right hq (by omega : 7*n≤3*r+n)).trans he

end Stage104
