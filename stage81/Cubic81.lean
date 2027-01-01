import Main81
import Short81
import Triple81

namespace Stage81
open Cubic850 Stage77 Stage78 Stage79 Stage80 Real
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1200

/-- All three residues are used. The result requires no input from a
    finite list of candidate pairs or from the paper argument. -/
theorem sharp81 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) :
    ∃ k : ℕ, 0<k ∧ t-3=Nat.gcd (t-3) (p-1)*k ∧ Nat.Coprime k 3 ∧
      b*k≤210 ∧ (b*k=210 → 3^1000≤p) := by
  obtain ⟨k,hk,hg,hc,hval⟩ := quotient79 h hpmin hca
  refine ⟨k,hk,hg,hc,?_⟩
  rcases lt_or_ge (b*k) 210 with hsm|hbig
  · exact ⟨by omega,by omega⟩
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  have hpL := primeLog79 hpmin
  have hp0 : 0<log p := by linarith only [hpL]
  have hw : 2*(b:ℝ)*k<w := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [he,hval]
  have hbk : (210:ℝ)≤(b:ℝ)*k := by exact_mod_cast hbig
  have hw0 : 0<w := by linarith only [hw,hbk]
  obtain ⟨ha,h1000,h100⟩ := caps81 h hpmin hca he hm
  have hbd : b < 428 := by
    have hb1 := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) b)
      (show (1:ℝ)≤k by exact_mod_cast (show 1≤k by omega))
    exact_mod_cast (show (b:ℝ)<428 by linarith only [hb1,ha,hw])
  have hdl : 17000000 < d := by
    by_contra! hsmall
    linarith only [(short81 h hpmin hca he hm).1 hsmall,hw,hbk]
  have hdu : d ≤ 1200000000000 := by
    have H := (starting80 h hpmin hca hm).2.2.2.2 (by decide)
    omega
  obtain ⟨s,x,z,_,hs,hs3,hsc,hx,hz,hx1,hz1,heq,hX,hZ⟩ := fold81 h hpmin hca hk hg hc
  obtain ⟨hp,_,_,_,_,_,h6,hpos,_⟩ := h
  have hb6 := Nat.le_of_dvd hpos h6
  have h6k := dvd_mul_of_dvd_left h6 k
  have he' : x^3*z^s ≡ 1 [ZMOD (p:ℤ)^d] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,heq,add_sub_cancel_left]
    exact dvd_mul_left _ _
  obtain ⟨R,hR,hxR,hzR⟩ := bezout81 3 s x z _ _ (by decide) hs hsc hx1 hz1 he'
  have htier {v : ℕ} (ht : (v:ℝ)*w≤t) : (v:ℝ) * log 3 ≤ log p := by
    apply le_of_mul_le_mul_left _ hw0
    linarith only [he,mul_le_mul_of_nonneg_right ht (log_pos (by norm_num : (1:ℝ)<3)).le]
  have hlog3 : 1 < log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith only [exp_one_lt_d9]
  have hpB : 1 ≤ (p:ℤ)^b := one_le_pow₀ (by omega)
  have hx0 : x≠0 := by intro h; rw [h,abs_zero] at hx; omega
  have b6 : (6:ℝ)≤b := by exact_mod_cast hb6
  have gap (W : ℝ) (hw' : w≤W*(2*(b:ℝ)*k)) :
      log |(z:ℝ)| ≤ W*b*log p := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*k by positivity)
    linarith only [mul_le_mul_of_nonneg_right hw' hp0.le,hZ,he]
  have block := fun (A C : ℕ) (W H : ℝ) =>
    triple81 p b d s A C x z R W H hp hb6 (by omega) hdu hpL (by omega)
      hR hxR hzR hx0 (hpB.trans_lt hz) (by simpa using hX)
  have hP : (6:ℝ)*34.5 ≤ (b:ℝ)*log p := mul_le_mul b6 hpL (by norm_num) (by positivity)
  rcases lt_or_ge (t:ℝ) (100*w) with hl|hl
  · exfalso
    apply block 5300 1400 1.706 0.907 (gap _ (by linarith only [hbk,h100 hl]))
    all_goals norm_num
    linarith only [hP]
  rcases lt_or_ge (t:ℝ) (1000*w) with ht|ht
  · have hp100 : 100≤log p := by
      have hh := htier (v:=100) (by simpa using hl)
      norm_num at hh
      linarith only [hh,hlog3]
    exfalso
    apply block 5100 1600 1.88 0.968 (gap _ (by linarith only [hbk,h1000 ht]))
    all_goals norm_num
    linarith only [mul_le_mul b6 hp100 (by norm_num) (by positivity)]
  have hh := htier (v:=1000) (by simpa using ht)
  have hp1000 : 1000≤log p := by norm_num at hh; linarith only [hh,hlog3]
  refine ⟨?_,fun _ => ?_⟩
  · by_contra! hbad
    have H : (216:ℝ)≤(b:ℝ)*k := by exact_mod_cast (show 216≤b*k by omega)
    apply block 5026 1650 1.982 0.9965 (gap _ (by linarith only [H,ha]))
    all_goals norm_num
    linarith only [mul_le_mul b6 hp1000 (by norm_num) (by positivity)]
  · have H : (3:ℝ)^1000 ≤ p := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rwa [Real.log_pow]
    exact_mod_cast H

theorem sixThreeSharp81 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) :
    ∃ k : ℕ, t-3=Nat.gcd (t-3) (p-1)*k ∧ k ∈ choices81 35 ∧ (k=35 → 3^1000≤p) := by
  obtain ⟨k,hk,hg,hc,ha,hb⟩ := sharp81 h hpmin hca hm
  refine ⟨k,hg,List.mem_filter.mpr ⟨?_,decide_eq_true hc⟩,fun he => hb (by omega)⟩
  exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by omega⟩

theorem sharpCounts81 : (choices81 35).length = 24 ∧ (choices81 34).length = 23 :=
  by decide +kernel

end Stage81
#print axioms Stage81.sharp81
#print axioms Stage81.sixThreeSharp81
#print axioms Stage81.sharpCounts81
