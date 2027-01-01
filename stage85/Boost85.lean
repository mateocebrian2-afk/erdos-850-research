import Range84

namespace Stage85
open Stage81 Stage77 Stage78 Stage79 Stage80 Stage84 Cubic850 Real Finset
set_option maxHeartbeats 3200000

private theorem monomial85 (x z : ℤ) (i j m : ℕ) (H : ℝ)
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
theorem triple85 (p b d s A C : ℕ) (x z R : ℤ) (W H : ℝ)
    (hp : p.Prime) (hb : 630≤b) (hd : 10000*b≤d) (hdu : d<p)
    (hpL : 34.5≤log p) (hs : s=1 ∨ s=2)
    (hR : (p:ℤ)^b ∣ R-1) (hxR : R^s ≡ x [ZMOD (p:ℤ)^d])
    (hzR : R^3*z ≡ 1 [ZMOD (p:ℤ)^d])
    (hx : x≠0) (hz : 1 < |z|)
    (hX : 3*log |(x:ℝ)| ≤ d*log p) (hZ : log |(z:ℝ)| ≤ W*b*log p)
    (ha : 3340≤A) (ha' : A≤5300) (hc : C≤3340) (ht : 10010≤A+3340+C)
    (hw : 0≤W) (haW : (A:ℝ)*W≤10000*H) (hbW : 1/3+0.334*W≤H)
    (hcW : 2/3+(C:ℝ)*W/10000≤H) (hgap : H≤0.9965) : False := by
  obtain ⟨m,n,l,hn,hl,hdm,hma,hnb,hlc,hk⟩ := lengths81 b d A C (by omega) hd ha ha' hc ht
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
      simpa using monomial85 x z 0 j m _ hx0 hz' hj (by simpa using h0 : _ ≤ H*d*log p)
    · rw [hj']
      simpa using monomial85 x z 1 j n _ hx0 hz' hj (by simpa using h1 : _ ≤ H*d*log p)
    · rw [hj']
      exact monomial85 x z 2 j l _ hx0 hz' hj (by simpa using h2)
  have hK : 0<K := by unfold K; omega
  have lower := estimate81 p b d K (3*m) R T f _ hp (by omega) hK hTK hN hR
    (fun i hi => hmod i (hT hi)) hne hsize
  have hKd : K ≤ d := by
    change 1000*K*b≤1591*d at hk
    nlinarith only [hk,hK,hb,Nat.mul_le_mul_left K hb]

  have hlog : log K ≤ log p := log_le_log (by positivity) (by exact_mod_cast hKd.trans hdu.le)
  have hc' : (T.card:ℝ) ≤ K+1 := by exact_mod_cast hcard
  have hn' : 1 ≤ (T.card:ℝ) := by
    exact_mod_cast (show 1≤T.card by
      by_contra! h
      rw [show T.card-1=0 by omega, zero_mul] at hN
      omega)
  have hkp : (K:ℝ)*630000 ≤ 1591*d := by
    change 1000*K*b≤1591*d at hk
    exact_mod_cast (show K*630000 ≤ 1591*d by nlinarith only [hk,Nat.mul_le_mul_left K hb])
  have hp0 : 0 < log p := by linarith
  have ht := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hc')
  have ht' := mul_le_mul_of_nonneg_right hn' hp0.le
  have ht'' := mul_le_mul_of_nonneg_left (show log 2 ≤ 0.03*log p by
    linarith [log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) K)
  linarith only [lower,ht,ht',ht'',mul_le_mul_of_nonneg_right hkp hp0.le,
    mul_le_mul_of_nonneg_right hgap (mul_pos hd0 hp0).le,mul_pos hd0 hp0]

/-- At the new lower bound on d, the depth requirement is automatic. -/
theorem depth85 {d w : ℝ} (hd : 0<d) (hl : 36.97 < log d)
    (hw : w < (log d+4)^2) : 1000000*w < d := by
  let v := (log d-36)/2
  have h1 : log d+4 ≤ 40 * exp v := by
    have := Real.add_one_le_exp v
    unfold v at *
    linarith
  have he : (2:ℝ)^36 ≤ exp 36 := by
    rw [show (36:ℝ)=(36:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
  calc
    _ < 1000000 * (40 * exp v)^2 := by
      have := pow_le_pow_left₀ (by linarith : 0≤log d+4) h1 2
      linarith
    _ = (1000000*40^2)*(exp v)^2 := by ring
    _ ≤ exp 36*(exp v)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [he]) (sq_nonneg _)
    _ = d := by
      rw [←Real.exp_nat_mul,←Real.exp_add]
      unfold v
      rw [show (36:ℝ)+↑(2:ℕ)*((log d-36)/2)=log d by push_cast;ring,Real.exp_log hd]

/-- The three interpolation columns work for every d in this branch.
    Only the strict inequality d < p is needed for the coefficient cost. -/
theorem boost85 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    ∃ k : ℕ, ∃ w : ℝ, 0<k ∧ t-3=Nat.gcd (t-3) (p-1)*k ∧ Nat.Coprime k 3 ∧
      w*log p=(t:ℝ)*log 3 ∧ 3.964*(b:ℝ)*k<w ∧
      2497.3<w ∧ 45.97<log d ∧ w<(log d+4)^2 ∧ 1000000*w<d := by
  obtain ⟨w,he,hw,hg',hl,hW⟩ := inverseShift84 h hpmin hca
  obtain ⟨k,hk,hg,hc,_⟩ := quotient79 h hpmin hca
  have hpL := primeLog79 hpmin
  have hb := family84 h
  have hp0 : 0<log p := by linarith
  have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have hb' : (630:ℝ)≤b := by exact_mod_cast hb
  have hbw := (slope81 h hpmin hca he (by linarith) hk hg hc).2.1
  have hbk := mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg (α:=ℝ) b)
  have hd0 : 0<(d:ℝ) := by linarith only [hg',hw,exp_pos (√w-4)]
  have hdeep := depth85 hd0 hl hW
  have hdb : 10000*b≤d := by
    exact_mod_cast (show 10000*(b:ℝ)≤d by linarith only [hdeep,hbw,hbk,hb'])
  have hdu := degree79 h hpmin hca
  have hcost : 3.964*(b:ℝ)*k<w := by
    by_contra! hn
    obtain ⟨s,x,z,_,hs,hs3,hsc,hx,hz,hx1,hz1,heq,hX,hZ⟩ := fold81 h hpmin hca hk hg hc
    obtain ⟨hp,_,_,_,_,_,h6,hpos,_⟩ := h
    have hb6 := Nat.le_of_dvd hpos h6
    have he' : x^3*z^s ≡ 1 [ZMOD (p:ℤ)^d] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd,heq,add_sub_cancel_left]
      exact dvd_mul_left _ _
    obtain ⟨R,hR,hxR,hzR⟩ := bezout81 3 s x z _ _ (by decide) hs hsc hx1 hz1 he'

    have hpB : 1 ≤ (p:ℤ)^b := one_le_pow₀ (by omega)
    have hx0 : x≠0 := by intro h; rw [h,abs_zero] at hx; omega
    have gap : log |(z:ℝ)| ≤ 1.982*b*log p := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*k by positivity)
      linarith only [mul_le_mul_of_nonneg_right hn hp0.le,hZ,he]
    apply triple85 p b d s 5026 1650 x z R 1.982 0.9965 hp hb hdb hdu hpL (by omega)
      hR hxR hzR hx0 (hpB.trans_lt hz) (by simpa using hX) gap
    all_goals norm_num
  have hw' : 2497.3<w := by linarith only [hcost,hbk,hb']
  have hs : 49.97 ≤ √w :=
    (le_sqrt (by norm_num) (by linarith only [hw'])).mpr (by linarith only [hw'])
  have hh := log_lt_log (exp_pos _) (show exp (√w-4) < d by linarith only [hg',hw'])
  rw [log_exp] at hh
  exact ⟨k,w,hk,hg,hc,he,hcost,hw',by linarith only [hs,hh],hW,hdeep⟩

end Stage85
#print axioms Stage85.triple85
#print axioms Stage85.depth85
#print axioms Stage85.boost85
