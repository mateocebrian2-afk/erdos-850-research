import Seed108

/-! Feed the two endpoint blocks to the lifting argument from a genuine
match. There is no bound on the central or endpoint multiplicities. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 2600000

private theorem supported108 {A M x t : ℕ} (ht : t+1=3*M)
    (hx : ¬3∣x) (hs : ∀ p : ℕ, p.Prime → p∣A → p∣x ∧ p∣t+1) :
    ∀ p : ℕ, p.Prime → p∣A → p∣x ∧ p∣M := by
  intro p hp hpa
  obtain ⟨hpx,hpe⟩ := hs p hp hpa
  rw [ht] at hpe
  refine ⟨hpx,(hp.dvd_mul.mp hpe).resolve_left ?_⟩
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
  exact hx (this ▸ hpx)

theorem bridge108 {x y t J K M : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (hm : t+1=3*M) (hm3 : M%3=1)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    10≤M ∧ M∣x*(x+2) ∧ M^3∣(y/x)*((y+2)/(x+2)) ∧
    (∀ k : ℕ, M^k≤2^k*((y+2)/(x+2)) → M^k∣(y/x)*((y+2)/(x+2))) ∧
    12*M+40*M^2+2*M^3≤3*(x*(x+2)) := by
  have hmon := (denominator106 hx hxy).mp hd
  obtain ⟨hj,hjt,hkj,p,hp,hpk,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 1<K := hp.one_lt.trans_le (Nat.le_of_dvd
    (by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega : 0<K) hpk)
  obtain ⟨A,C,ha,hc,hac,hA,hC,hea,hec,hsa,hsc⟩ := rowsSymbol107 hx hxy hs hmon ht
  obtain ⟨B,hb,hB,heb,hsb⟩ := central107 hx hxy hs hmon ht
  have ha' : y/x=A := by rw [hA,Nat.mul_div_cancel_left _ hx]
  have hc' : (y+2)/(x+2)=C := by rw [hC,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  have hb' : (y+1)/(x+1)=B := by rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  rw [ha',hc',hb'] at hn
  rw [ha',hc']
  have hsA := supported108 hm (by omega : ¬3∣x) hsa
  have hsC := supported108 hm (by omega : ¬3∣x+2) hsc
  have hk3 : 3∣K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hmk : M.Coprime K := by
    apply Nat.coprime_of_dvd
    intro l hl hlm hlk
    have hle : l∣t+1 := by rw [hm];exact dvd_mul_of_dvd_right hlm _
    have hl3 : l∣3 := by
      rcases hred with ⟨_,_⟩|⟨_,_,_⟩
      · rw [show t+1=2*K+3 by omega] at hle
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hlk 2)).mp hle
      rw [show t+1=K+3 by omega] at hle
      exact (Nat.dvd_add_right hlk).mp hle
    have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3
    subst l
    omega
  have hmj : M.Coprime J := by
    apply Nat.coprime_of_dvd
    intro l hl hlm hlj
    have hle : l∣t+1 := by rw [hm];exact dvd_mul_of_dvd_right hlm _
    exact hl.not_dvd_one ((Nat.dvd_add_right (hlj.trans hjt)).mp hle)
  obtain ⟨s,hbs⟩ : ∃ s : ℕ, s*B+K=J*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h] at heb
      exact ⟨1,by linarith only [heb,h']⟩
    rw [h] at heb
    exact ⟨2,by omega⟩
  have hsB (l : ℕ) (hl : l.Prime) (hlb : l∣B) : l∣K := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hlb s)).mp
    rw [hbs]
    exact dvd_mul_of_dvd_right (dvd_pow (hsb l hl hlb) (by decide)) _
  have rank (l m v w : ℕ) (h : B^l*K^m=B^v*K^w) : l=v ∧ m=w := by
    have hkb : K<B := by
      have hh' := Nat.mul_le_mul_left t (show 4≤(x+1)^2 by nlinarith)
      rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩
    · exact centerRankSymbol107 hx hxy hs ht (by omega) hB hk hkb h
    exact oddRank108 (X:=x+1) hk hkb (by omega) hk3 (by rw [show K+2=t by omega];omega) h
  have hr := isolate108 ha hc hb hk hj (by omega) hm hac hmk hmj hkj hk3
    (fun p hp h => (hsA p hp h).2) (fun p hp h => (hsC p hp h).2) hsB rank hn
  have hx6 := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  rw [show t=3*M-1 by omega] at hea hec
  exact seed108 hx6 h3 hm3 ha hc hac hsA hsC hea (by rw [mul_right_comm _ x];exact hec) hr
end Stage108
