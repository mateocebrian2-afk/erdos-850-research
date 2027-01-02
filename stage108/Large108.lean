import Bridge108
import ExponentThree108

/-! No six-factor dependence when X divides the central multiplier
and both X and T−2 have the indicated 3-divisibility. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 2200000

theorem large108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let Z := x*(x+2)
    let W := (y/x)*((y+2)/(x+2))
    t+1=3*M ∧ M%3=1 ∧ 10≤M ∧ M∣Z ∧ K<x+1 ∧
    12*M+40*M^2+2*M^3≤3*Z ∧
    (∀ k : ℕ, M^k≤2^k*((y+2)/(x+2)) → M^k∣W) ∧
    (382≤M → M^4∣W ∧ M^4<9*Z) ∧
    (3538≤M → M^5∣W ∧ M^5<27*Z) ∧
    (32566≤M → M^6∣W ∧ M^6<81*Z) ∧
    (99370≤M → M^7∣W ∧ M^7<81*Z) ∧
    (906214≤M → M^8∣W ∧ M^8<243*Z) ∧
    (8243170≤M → M^9∣W ∧ M^9<729*Z) ∧
    (224532838≤M → M^10∣W ∧ M^10<6561*Z) := by
  let M := (t+1)/3
  have hm : t+1=3*M := by unfold M;rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hm3 : M%3=1 := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  obtain ⟨h10,hz,hpow,hf,hbound⟩ := bridge108 hx hxy hs hd ht hred h3 hm hm3 hn
  have hlt : K<x+1 := by
    have hkm : K<3*M := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    by_contra! h
    linarith only [hbound,Nat.pow_le_pow_left (h.trans hkm.le) 2,
      show 0≤M^2 by positivity,show 0≤M^3 by positivity,show 0≤M by omega]
  have hmon := (denominator106 hx hxy).mp hd
  obtain ⟨A,C,_,_,_,hA,hC,hea,hec,_⟩ := rowsSymbol107 hx hxy hs hmon ht
  have ha' : y/x=A := by rw [hA,Nat.mul_div_cancel_left _ hx]
  have hc' : (y+2)/(x+2)=C := by rw [hC,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  have hx6 := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  rw [ha',hc'] at hpow hf
  rw [show t=3*M-1 by omega] at hea hec
  rw [mul_right_comm] at hec
  have hh := bootstrapThree108 h10 hm3 hx6 h3 hz hea hec hpow (fun i h => hf i h.le)
  dsimp only
  rw [ha',hc']
  exact ⟨hm,hm3,h10,hz,hlt,hbound,hf,hh.2⟩

theorem centerDiv108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hc : (x+1)^2∣y+1) : x+1∣K := by
  obtain ⟨B,_,hB,he,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [pow_two,hB] at hc
  have hb := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<x+1) hc
  have hdj := dvd_mul_of_dvd_right (dvd_pow_self (x+1) (by decide : 2≠0)) J
  rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
  · rw [h] at he
    exact (Nat.dvd_add_right hb).mp (by rwa [show B+K=J*(x+1)^2 by linarith only [he,h']])
  rw [h] at he
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hb 2)).mp (by rwa [show 2*B+K=J*(x+1)^2 by omega])

theorem nineRank108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K) (hc : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J := by
  by_contra hn
  obtain ⟨_,_,_,_,hlt,_⟩ := large108 hx hxy hs hd ht hred h3 h9 hn
  obtain ⟨hj,_,_,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hk (centerDiv108 hx hxy hs hd ht hred hc))) hlt
end Stage108
