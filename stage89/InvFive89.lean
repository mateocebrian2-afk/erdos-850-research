import InvSlots89

namespace Stage89
open Cubic850 Stage79 Stage80 Stage81 Real Finset
set_option maxHeartbeats 2400000

private theorem slotLength89 {b d : ℕ} (hb : 500 ≤ b) (hd : 2000*b ≤ d) :
    ∃ m : ℕ, d ≤ 5*m*b ∧ 1000*m*b ≤ 201*d ∧ (21*m+84)*100 ≤ d := by
  let m := d/(5*b)+1
  have h1 := Nat.lt_div_mul_add (a:=d) (show 0<5*b by omega)
  have h2 := Nat.div_mul_le_self d (5*b)
  have hd' : d ≤ 5*m*b := by unfold m; nlinarith only [h1]
  have hm : 1000*m*b ≤ 201*d := by unfold m; nlinarith only [h2,hd]
  have hsmall : (21*m+84)*100 ≤ d := by
    nlinarith only [hm,hd,hb,Nat.mul_le_mul_left m hb]
  exact ⟨m,hd',hm,hsmall⟩

private theorem fiveCost89 {b d m u i j : ℕ} {P X Z : ℝ} (hu : 9 ≤ u)
    (hi : i ≤ 4) (hj : j ≤ m) (hm : 1000*m*b ≤ 201*d)
    (hp : 0 < P) (hx : 0 ≤ X) (hz : 0 ≤ Z) (hX : (u:ℝ)*X ≤ d*P)
    (hZ : 2*Z ≤ 5.41*b*P) :
    (i:ℝ)*X + j*Z ≤ 0.989*d*P := by
  have h1 : (9:ℝ)*X ≤ d*P :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (9:ℝ) ≤ u) hx).trans hX
  have h2 := mul_le_mul_of_nonneg_right (show (1000:ℝ)*m*b ≤ 201*d by exact_mod_cast hm) hp.le
  linarith only [h1,h2,mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ 4) hx,
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ m) hz,
    mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α:=ℝ) m),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp.le]

/-- A rectangular grid with five columns excludes small shifts for the first
    seven odd exponents above seven. The larger exponents use productBroad79. -/
theorem five89 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000 < p) (hca : c < a) (hb : 500 ≤ b) (hu : 9 ≤ u)
    (he : w*log p=(t:ℝ)*log 3) : 5.41*(b:ℝ) < w := by
  have hpL := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith only [hpL]
  have hb' : (500:ℝ)≤b := by exact_mod_cast hb
  by_contra! hlow
  have hu' : u ≤ 21 := by
    by_contra! hh
    have hlarge := productBroad79 h hpmin hca hb
    rw [←he] at hlarge
    have hh' : (22:ℝ) ≤ u := by exact_mod_cast (show 22 ≤ u by omega)
    have hprod := lt_of_mul_lt_mul_right (show (b:ℝ)*u*log p < 4.014*w*log p by
      linarith only [hlarge]) hp0.le
    linarith only [hprod,hb',hlow,mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α:=ℝ) b)]
  obtain ⟨k,hk,hg,hc,hkw⟩ := quotient79 h hpmin hca
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hw : 450 ≤ w := by
    rw [←he] at hkw
    have h' := lt_of_mul_lt_mul_right hkw hp0.le
    linarith only [h',hb',mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) b)]
  have hdeep := depth81 h hpmin hca he hw
  obtain ⟨m,hdm,hmb,hmd⟩ := slotLength89 hb hdeep
  have hdu := degree79 h hpmin hca
  obtain ⟨s,x,z,_,hs,hsu,hsc,hx,hz,hx1,hz1,heq,hX,hZ⟩ := fold81 h hpmin hca hk hg hc
  obtain ⟨hp,_,_,_,_,_,_,hb0,hd,_,_,_,_,_,_⟩ := h
  have he' : x^u*z^s ≡ 1 [ZMOD (p:ℤ)^d] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,heq,add_sub_cancel_left]
    exact dvd_mul_left _ _
  obtain ⟨R,hR,hxR,hzR⟩ := bezout81 u s x z _ _ (by omega) hs hsc hx1 hz1 he'
  obtain ⟨E,S,f,hS,hf,hsub,hE,htrans,hmod,hshape⟩ :=
    invSlots89 (m:=m) hu hu' hsc hsu hxR hzR
  have hpB : 1 ≤ (p:ℤ)^b := one_le_pow₀ (by omega)
  have hz1 : z≠1 := by intro hh; rw [hh,abs_one] at hz;omega
  let K := 21*m+84
  obtain ⟨T,hT,hcount,hne⟩ := subset81 K u E S z f hz1 hf hsub hE htrans
  have hTK : T ⊆ range (K+1) := hT.trans hE
  have hcard := card_le_card hTK
  rw [card_range] at hcard
  have hN : d≤(T.card-1)*b := hdm.trans (Nat.mul_le_mul_right _ (by omega))
  have hx0 : 1 ≤ |(x:ℝ)| := by exact_mod_cast hpB.trans hx.le
  have hz0 : 1 ≤ |(z:ℝ)| := by exact_mod_cast hpB.trans hz.le
  have hz' : 2*log |(z:ℝ)| ≤ 5.41*b*log p := by
    linarith only [he,hZ,mul_le_mul_of_nonneg_right hlow hp0.le,
      mul_le_mul_of_nonneg_right hk' (log_nonneg hz0)]
  have hsize (a : ℕ) (ha : a ∈ T) : |(f a:ℝ)| ≤ Real.exp (0.989*d*log p) := by
    obtain ⟨i,j,hi,hj,heq⟩ := hshape a (hT ha)
    have hx' : 0 < |(x:ℝ)| := by linarith only [hx0]
    have hz'' : 0 < |(z:ℝ)| := by linarith only [hz0]
    rw [heq]
    push_cast
    rw [abs_mul,abs_pow,abs_pow,←Real.log_le_iff_le_exp (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    exact fiveCost89 hu hi hj hmb hp0 (log_nonneg hx0) (log_nonneg hz0) hX hz'
  have hK : 0<K := by unfold K; omega
  have lower := estimate81 p b d K (u*m) R T f _ hp hb0 hK hTK hN hR
    (fun i hi => hmod i (hT hi)) hne hsize
  have hKd : K ≤ d := by unfold K;omega
  have hlog : log K ≤ log p := log_le_log (by positivity) (by exact_mod_cast hKd.trans hdu.le)
  have hcost : (K:ℝ)*100 ≤ d := by exact_mod_cast hmd
  have hc' : (T.card:ℝ) ≤ K+1 := by exact_mod_cast hcard
  have hn' : 1 ≤ (T.card:ℝ) := by exact_mod_cast (show 1≤T.card by omega)
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  linarith only [lower,mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hc'),
    mul_le_mul_of_nonneg_right hn' hp0.le,mul_le_mul_of_nonneg_right hcost hp0.le,
    mul_le_mul_of_nonneg_left (show log 2 ≤ 0.021*log p by linarith only [log_two_lt_d9,hpL])
      (Nat.cast_nonneg (α:=ℝ) K),mul_pos hd0 hp0]

end Stage89
#print axioms Stage89.five89
