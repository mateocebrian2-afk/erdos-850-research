import RowsStrip108
import RankEdge108

/-! A match with 9 dividing K and a central base prime to 3
forces E to divide AC whenever the rank is below six. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 2600000

theorem bridgeStrip108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : ¬3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    t+1∣(y/x)*((y+2)/(x+2)) := by
  obtain ⟨M,hm,hm3⟩ : ∃ M : ℕ, t+1=3*M ∧ M%3=1 := by
    refine ⟨(t+1)/3,?_⟩
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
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
      have hh' := Nat.mul_le_mul_left t (show 4≤(x+1)^2 by nlinarith only [hx])
      rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩
    · exact centerRankSymbol107 hx hxy hs ht (by omega) hB hk hkb h
    exact oddRank108 (X:=x+1) hk hkb (by omega) hk3 (by rw [show K+2=t by omega];omega) h
  have hx6 := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  have ht0 : 0<t := by omega
  have ha3 : 3*M<A := by
    have := Nat.mul_lt_mul_of_pos_left (show 2<(x+1)*(x+2) by nlinarith only [hx6]) ht0
    linarith only [this,hea,hm]
  have hc3 : 3*M<C := by
    have := Nat.mul_lt_mul_of_pos_left (show 2<(x+1)*x by nlinarith only [hx6]) ht0
    linarith only [this,hec,hm]
  obtain ⟨a,R,hRa,hR,haR,hsR⟩ := rowStrip108 (d:=x+3) hm hm3
    (by linarith only [hea] : 2*A=2*(t+1)+t*x*(x+3)) (by omega) ha3 hsa
  obtain ⟨c,S,hSc,hS,hcS,hsS⟩ := rowStrip108 (d:=x-1) hm hm3
    (by linarith only [hec,congrArg (t*(x+2)* ·) (show x-1+1=x by omega)] :
      2*C=2*(t+1)+t*(x+2)*(x-1)) (by omega) hc3 hsc
  have h3ac : 3∣3^a*3^c := by
    rcases (show 3∣x ∨ 3∣x+2 by omega) with hh|hh
    · exact dvd_mul_of_dvd_left (haR hh) _
    exact dvd_mul_of_dvd_right (hcS hh) _
  exact bothStrip108 hb hk hj (by omega) hm hac hmk hmj hkj hk3 hRa hSc hR hS h3ac hsR hsS hsB rank hn

theorem rankStrip108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : ¬3∣x+1) (h9 : 9∣K) (hc : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J := by
  by_contra hn
  exact hn (fullRankEdge108 hx hxy hs hd ht hred (bridgeStrip108 hx hxy hs hd ht hred h3 h9 hn) hc)
end Stage108
