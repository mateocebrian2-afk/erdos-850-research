import Local103

/-! A common excess for the two endpoints gives an integer after
removing the entire center gcd from the gap. -/
namespace Stage104
open Stage95 Stage98
set_option maxHeartbeats 1600000

def loss104 (x y : ℕ) := part95 (x+1) (y+1) 1
def gain104 (x y : ℕ) := part95 (y+1) (x+1) 1
def edge104 (x y k : ℕ) := (part95 y x k).lcm (part95 (y+2) (x+2) k)

theorem edgeSpec104 {x y : ℕ} (hy : 0<y) (k : ℕ) :
    0<edge104 x y k ∧ y∣edge104 x y k*x^k ∧ y+2∣edge104 x y k*(x+2)^k := by
  have aux {a b e : ℕ} (h : part95 b a k ∣ e) : b∣e*a^k := by
    have hh := mul_dvd_mul h (Nat.gcd_dvd_right b (a^k))
    rw [part95,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hh
    exact hh
  exact ⟨Nat.lcm_pos (partPos95 hy _ _) (partPos95 (by omega) _ _),
    aux (Nat.dvd_lcm_left _ _),aux (Nat.dvd_lcm_right _ _)⟩

private theorem toStep104 {a b E k : ℕ} (hab : a<b) (h : b ∣ E*a^k) :
    b ∣ E*(b-a)^k := by
  have he : b∣b-a+a := by rw [Nat.sub_add_cancel hab.le]
  induction k generalizing E with
  | zero => simpa only [pow_zero,mul_one] using h
  | succ k ih =>
    have hv : b ∣ E*a*(a^k) := by rw [mul_assoc,←pow_succ']; exact h
    have hd := ih hv
    have hh := dvd_mul_of_dvd_right he (E*(b-a)^k)
    rw [mul_add,mul_right_comm E _ a] at hh
    rw [pow_succ,←mul_assoc]
    exact (Nat.dvd_add_left hd).mp hh

theorem stepMultiple104 {x y E k : ℕ} (hxy : x<y)
    (h0 : y∣E*x^k) (h2 : y+2∣E*(x+2)^k) :
    y*(y+2)∣2*E*(gain104 x y-loss104 x y)^k := by
  let G := (x+1).gcd (y+1)
  have hc : G.Coprime (y*(y+2)) := by
    have hh (t : ℕ) : t.Coprime (t+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _) ((hh y).symm.mul_right (hh (y+1)))
  have hd : y.gcd (y+2)∣2 :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left y (y+2))).mp (Nat.gcd_dvd_right _ _)
  have hv : y+2∣E*(y-x)^k := by simpa using toStep104 (by omega : x+2<y+2) h2
  have hm := mul_dvd_mul hd (Nat.lcm_dvd (toStep104 hxy h0) hv)
  rw [Nat.gcd_mul_lcm,←mul_assoc] at hm
  have hu : G*(gain104 x y-loss104 x y)=y-x := by
    rw [Nat.mul_sub]
    unfold G gain104 loss104
    rw [(reduce98 (x+1) (y+1)).2,(reduce98 (x+1) (y+1)).1]
    omega
  rw [←hu,mul_pow,←mul_assoc,mul_comm (2*E),mul_assoc] at hm
  exact (hc.symm.pow_right k).dvd_of_dvd_mul_left hm

end Stage104
