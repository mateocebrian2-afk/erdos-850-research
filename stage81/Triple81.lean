import Grid81
import Support81
import Retain81
import Estimate81

namespace Stage81
open Real Finset
set_option maxHeartbeats 3200000

private theorem monomial81 (x z : ℤ) (i j m : ℕ) (H : ℝ)
    (hx : 0 < |(x:ℝ)|) (hz : 1 ≤ |(z:ℝ)|) (hj : j≤m)
    (hh : (i:ℝ)*log |(x:ℝ)|+m*log |(z:ℝ)| ≤ H) :
    |((x^i*z^j:ℤ):ℝ)| ≤ exp H := by
  have hz0 : 0 < |(z:ℝ)| := by linarith
  push_cast
  rw [abs_mul,abs_pow,abs_pow,←Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  exact le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (show (j:ℝ)≤m by exact_mod_cast hj) (log_nonneg hz)) _) hh

/-- Interpolation with all three residues and unequal column lengths. -/
theorem triple81 (p b d s A C : ℕ) (x z R : ℤ) (W H : ℝ)
    (hp : p.Prime) (hb : 6≤b) (hd : 10000*b≤d) (hdu : d≤1200000000000)
    (hpL : 34.5≤log p) (hs : s=1 ∨ s=2)
    (hR : (p:ℤ)^b ∣ R-1) (hxR : R^s ≡ x [ZMOD (p:ℤ)^d])
    (hzR : R^3*z ≡ 1 [ZMOD (p:ℤ)^d])
    (hx : x≠0) (hz : 1 < |z|)
    (hX : 3*log |(x:ℝ)| ≤ d*log p) (hZ : log |(z:ℝ)| ≤ W*b*log p)
    (ha : 3340≤A) (ha' : A≤5300) (hc : C≤3340) (ht : 10010≤A+3340+C)
    (hw : 0≤W) (haW : (A:ℝ)*W≤10000*H) (hbW : 1/3+0.334*W≤H)
    (hcW : 2/3+(C:ℝ)*W/10000≤H) (hgap : 18.3 < (1-H)*b*log p) : False := by
  obtain ⟨m,n,l,hn,hl,hdm,hma,hnb,hlc,hk⟩ := lengths81 b d A C hb hd ha ha' hc ht
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hz1 : z ≠ 1 := by intro h; simp [h] at hz
  obtain ⟨E,S,f,hS,hf,hsub,hE,htrans,hmod,hshape⟩ :=
    support81 s m n l x z R _ hs hn hl hx hz0 hxR hzR
  let K := 3*m+4
  obtain ⟨T,hT,hcount,hne⟩ := subset81 K 3 E S z f hz1 hf hsub hE htrans
  have hTK : T ⊆ range (K+1) := hT.trans hE
  have hcard := card_le_card hTK
  rw [card_range] at hcard
  have hN : d≤(T.card-1)*b := hdm.trans (Nat.mul_le_mul_right _ (by omega))
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  obtain ⟨h0,h1,h2⟩ := gridCost81 b d m n l A C _ _ _ W H hd0 hpL hw
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hma)
    (by exact_mod_cast hnb) (by exact_mod_cast hlc) hX hZ haW hbW hcW
  have hx0 : 0 < |(x:ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have hz' : 1 ≤ |(z:ℝ)| := by exact_mod_cast hz.le
  have hsize (i : ℕ) (hi : i ∈ T) : |(f i:ℝ)| ≤ Real.exp (H*d*log p) := by
    rcases hshape i (hT hi) with ⟨j,hj,hj'⟩|⟨j,hj,hj'⟩|⟨j,hj,hj'⟩
    · rw [hj']
      simpa using monomial81 x z 0 j m _ hx0 hz' hj (by simpa using h0 : _ ≤ H*d*log p)
    · rw [hj']
      simpa using monomial81 x z 1 j n _ hx0 hz' hj (by simpa using h1 : _ ≤ H*d*log p)
    · rw [hj']
      exact monomial81 x z 2 j l _ hx0 hz' hj (by simpa using h2)
  have hK : 0<K := by unfold K; omega
  have lower := estimate81 p b d K (3*m) R T f _ hp (by omega) hK hTK hN hR
    (fun i hi => hmod i (hT hi)) hne hsize
  have hKd : K ≤ d := by
    change 1000*K*b≤1591*d at hk
    nlinarith only [hk,hK,hb,Nat.mul_le_mul_left K hb]
  have hlog : log K ≤ 29 := by
    have H' := log_le_log (show (0:ℝ)<K by positivity)
      (show (K:ℝ)≤2^41 by exact_mod_cast (show K≤2^41 by omega))
    rw [Real.log_pow] at H'
    push_cast at H'
    linarith only [H',log_two_lt_d9]
  have hNr : (d:ℝ)≤((T.card:ℝ)-1)*b := by
    have hNr' : (d:ℝ)≤((T.card-1:ℕ):ℝ)*b := by exact_mod_cast hN
    rwa [Nat.cast_sub (by omega : 1≤T.card),Nat.cast_one] at hNr'
  exact (not_lt_of_ge lower) (finalCost81 b d K T.card (log p) H
    (by exact_mod_cast hb) hd0 (by positivity) (by exact_mod_cast hk)
    (by exact_mod_cast hcard) hNr hlog hgap)

end Stage81
#print axioms Stage81.triple81
