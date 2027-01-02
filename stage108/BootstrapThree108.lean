import SmallThree108
import Order4Three108
import Order5Three108
import Order6Three108
import Order7Three108
import Order8Three108
import Order9Three108
import Order10Three108

/-! Feeding the expansion back into the endpoint power divisibilities. -/
namespace Stage108
set_option maxHeartbeats 2400000

private theorem nextThree108 {M C Z a d n : ℕ} (hm : 0<M) (hd : d≤2^(n+1))
    (hC : M*Z<C) (hf : ∀ i : ℕ, M^i < 2^i*C → M^i∣a)
    (h : M^n < d*Z) : M^(n+1)∣a := by
  apply hf
  rw [pow_succ' M]
  calc
    _ < M*(d*Z) := Nat.mul_lt_mul_of_pos_left h hm
    _ = d*(M*Z) := by ring
    _ ≤ 2^(n+1)*(M*Z) := Nat.mul_le_mul_right _ hd
    _ < _ := Nat.mul_lt_mul_of_pos_left hC (by positivity)

theorem bootstrapThree108 {M x A C : ℕ} (hm : 10≤M) (h3 : M%3=1) (hx : 6≤x)
    (hx3 : 3∣x+1) (hz : M∣x*(x+2))
    (ha : 2*A=2+(3*M-1)*(x+1)*(x+2)) (hc : 2*C=2+(3*M-1)*x*(x+1))
    (hd : M^3∣A*C) (hf : ∀ i : ℕ, M^i < 2^i*C → M^i∣A*C) :
    let Z := x*(x+2)
    12*M+40*M^2+2*M^3≤3*Z ∧
    (382≤M → M^4∣A*C ∧ M^4<9*Z) ∧
    (3538≤M → M^5∣A*C ∧ M^5<27*Z) ∧
    (32566≤M → M^6∣A*C ∧ M^6<81*Z) ∧
    (99370≤M → M^7∣A*C ∧ M^7<81*Z) ∧
    (906214≤M → M^8∣A*C ∧ M^8<243*Z) ∧
    (8243170≤M → M^9∣A*C ∧ M^9<729*Z) ∧
    (224532838≤M → M^10∣A*C ∧ M^10<6561*Z) := by

  have he := equationThree108 (by omega) ha hc
  have hC : M*(x*(x+2)) < C := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show 3*(10+j)-1=29+3*j by omega] at hc
    linarith only [hc,show 0≤k by omega,show 0≤j by omega,show 0≤k^2 by positivity,
      show 0≤j*k by positivity,show 0≤j*k^2 by positivity]
  have h0 := allHeightThree108 hm h3 hx hx3 hz ha hc hd (hf 4)
  have hl3 : M^3 < 3*(x*(x+2)) := by
    have : 0<M^3 := by positivity
    omega
  have hl4 (h : 382≤M) : M^4∣A*C ∧ M^4<9*(x*(x+2)) := by
    have hu := nextThree108 (n:=3) (d:=3) (by omega : 0<M)
      (by decide) hC hf hl3
    exact ⟨hu,order4Three108 h h3 hz he hu⟩
  have hl5 (h : 3538≤M) : M^5∣A*C ∧ M^5<27*(x*(x+2)) := by
    have hu := nextThree108 (n:=4) (d:=9) (by omega : 0<M)
      (by decide) hC hf (hl4 (by omega)).2
    exact ⟨hu,order5Three108 h h3 hz he hu⟩
  have hl6 (h : 32566≤M) : M^6∣A*C ∧ M^6<81*(x*(x+2)) := by
    have hu := nextThree108 (n:=5) (d:=27) (by omega : 0<M)
      (by decide) hC hf (hl5 (by omega)).2
    exact ⟨hu,order6Three108 h h3 hz he hu⟩
  have hl7 (h : 99370≤M) : M^7∣A*C ∧ M^7<81*(x*(x+2)) := by
    have hu := nextThree108 (n:=6) (d:=81) (by omega : 0<M)
      (by decide) hC hf (hl6 (by omega)).2
    exact ⟨hu,order7Three108 h h3 hz he hu⟩
  have hl8 (h : 906214≤M) : M^8∣A*C ∧ M^8<243*(x*(x+2)) := by
    have hu := nextThree108 (n:=7) (d:=81) (by omega : 0<M)
      (by decide) hC hf (hl7 (by omega)).2
    exact ⟨hu,order8Three108 h h3 hz he hu⟩
  have hl9 (h : 8243170≤M) : M^9∣A*C ∧ M^9<729*(x*(x+2)) := by
    have hu := nextThree108 (n:=8) (d:=243) (by omega : 0<M)
      (by decide) hC hf (hl8 (by omega)).2
    exact ⟨hu,order9Three108 h h3 hz he hu⟩
  have hl10 (h : 224532838≤M) : M^10∣A*C ∧ M^10<6561*(x*(x+2)) := by
    have hu := nextThree108 (n:=9) (d:=729) (by omega : 0<M)
      (by decide) hC hf (hl9 (by omega)).2
    exact ⟨hu,order10Three108 h h3 hz he hu⟩
  exact ⟨h0,hl4,hl5,hl6,hl7,hl8,hl9,hl10⟩

end Stage108
