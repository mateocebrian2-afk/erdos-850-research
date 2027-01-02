import BridgeStrip108

/-! No denominator is left on the E side of E/H in this rank-five case. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2300000

theorem fullStrip108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : ¬3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    t+1∣x*(x+2) := by
  have he := bridgeStrip108 hx hxy hs hd ht hred h3 h9 hn
  obtain ⟨G,U,V,_,hg,hE,hH,_,_,_,_,_,_,hu,_⟩ := compressEdge108 hx hxy hs hd ht
  obtain ⟨_,n,rfl⟩ := hu he
  have ht3 : 3∣t+1 ∧ ¬9∣t+1 := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hh : 3∣G := by
    rw [hg]
    refine Nat.dvd_gcd ht3.1 ?_
    rcases (show 3∣x ∨ 3∣x+2 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  by_cases h : n=0
  · rw [h,pow_zero,mul_one] at hE
    rw [hE,hH]
    exact dvd_mul_right _ _
  have h9' : 9∣t+1 := by rw [hE];exact mul_dvd_mul hh (dvd_pow_self 3 h)
  exact (ht3.2 h9').elim

end Stage108
