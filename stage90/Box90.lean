import Box89
import Large90
import SmCut90

namespace Stage90
open Real Cubic850 Stage80 Stage85 Stage87 Stage89
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 50000
variable {p q a b c d t u r : ℕ} {w : ℝ}

/-- The factor 420 holds for the full height on the increasing strip. -/
private theorem dirPlan90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hp : 40000 ≤ p) (hw : 266 ≤ w) (he : w*log p=(t:ℝ)*log 3) :
    420*w < log ((2:ℝ)^c*p^d+1)/log p := by
  have hw0 : 0<w := by linarith only [hw]
  have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
    (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans hp) : (3:ℝ)^9 ≤ p)
  rw [Real.log_pow] at h9
  push_cast at h9
  have h9t : 9*w ≤ t := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<log 3 by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
  rcases le_total w 6250 with h|h
  · exact dirHeight89 H hw0 he (by norm_num : (1:ℝ)≤420) (plan87 t w hw h h9t)
  have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6250) h 3
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hcub] : 420 ≤ 32*w^3) hw0.le)
    (dirHeight89 H hw0 he (by linarith only [hcub] : (1:ℝ) ≤ 32*w^3)
      (reuse85 h (by linarith only [h9t,hw0])))

private theorem dirShort90 (hp : 40000 ≤ p)
    (hy : 2^c*p^d+1=3^t*q^u) (h : 3^t*q^u < (2^c)^2) (hc : c < 24576) :
    log ((2:ℝ)^c*p^d+1)/log p < 3216 := by
  have hv : (2:ℕ)^49152 < 40000^3216 := by decide +kernel
  have hi : 2^c*p^d+1 < p^3216 := by
    rw [hy]
    rw [←pow_mul] at h
    exact h.trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : c*2≤49152)).trans
      (hv.le.trans (Nat.pow_le_pow_left hp _)))
  have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  apply (div_lt_iff₀ (log_pos hp1)).mpr
  have hh := log_lt_log (by positivity : 0 < (2:ℝ)^c*p^d+1)
    (by exact_mod_cast hi : (2:ℝ)^c*p^d+1 < p^3216)
  rw [log_pow] at hh
  simpa only [Nat.cast_ofNat] using hh

/-- Keep the distinction between the four direct estimates in stage 89.
    Only the large c, binary-dominant case can require the larger product
    cutoff, and that case already requires u ≤ 75. -/
theorem directTail90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hbd : b < d) (hac : a ≤ c) (hu76 : 76 ≤ u) : b*u < 6508 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := id H
  obtain ⟨hr1,_,_,htc,_,_,_,_,hpq,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  obtain ⟨_,_,_,_,_,_,_,_,hdiv,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  obtain ⟨h40,h2p⟩ := dirStrip89 H hbd hac
  have hx' : 2^a*p^b+1=3*q := by simpa [hr1] using hx
  have hqle := post_balance850 h40 ha hac ht h2p hdiv hx'
  rw [Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  let w := (t:ℝ)*log 3/log p
  let z := log q/log p
  obtain ⟨hw,_,hbl,hdw,hbw,hY⟩ := norm_log850 h5 h11 (by omega) hu hpq hy hhalf
  rw [min_eq_left hbd.le] at hbw
  change (b:ℝ)<z at hbl
  change 2*(b:ℝ)<w at hbw
  change (d:ℝ)<w+u*z at hdw
  change log ((2:ℝ)^c*p^d+1)/log p = w+u*z at hY
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hz : z < (b:ℝ)+2 := by
    have hh := log_lt_log (by exact_mod_cast hq.pos : (0:ℝ)<q)
      (by exact_mod_cast hqle : (q:ℝ)<(p:ℝ)^(b+2))
    rw [log_pow] at hh
    push_cast at hh
    exact (div_lt_iff₀ hpl).mpr hh
  have h6' : (6:ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb h6
  have hz' : z ≤ 2*(b:ℝ) := by linarith only [hz,h6']
  have hz0 : 0<z := by linarith only [hbl,h6']
  have hu0 : 0<(u:ℝ) := by exact_mod_cast (show 0<u by omega)
  rcases lt_or_ge (3^t*q^u) ((2^c)^2) with hh|hh
  · rcases lt_or_ge c 24576 with hl|hl
    · have hsmall := dirShort90 h40 hy hh hl
      rw [hY] at hsmall
      exact_mod_cast (show (b:ℝ)*u < 6508 by
        linarith only [hsmall,hw,mul_lt_mul_of_pos_left hbl hu0])
    have h38 := binaria850 hp hq h5 h11 hl (by omega) hu ho htc hy.symm hh
    have h76 := hh.trans (Nat.pow_lt_pow_left h38 (by decide : 2 ≠ 0))
    rw [←pow_mul] at h76
    have hu' := (Nat.pow_lt_pow_iff_right hq.one_lt).mp
      ((Nat.le_mul_of_pos_left (q^u) (by positivity : 0<3^t)).trans_lt h76)
    omega
  · have hgap := dirGap89 ⟨h40,h2p⟩ H hbd hac (by omega) hh
    have hw' : w < 266 := by
      by_contra! h
      have hbig := dirPlan90 H h40 h he
      rw [hY] at hbig
      linarith only [hbig,h,hgap,mul_le_mul_of_nonneg_left hz' hu0.le]
    exact_mod_cast (show (b:ℝ)*u < 6508 by linarith only [hgap,hw'])

theorem rounded90 (hd : 0 < d) (hl : log d < 53) :
    d < 104200000000000000000000 := by
  have he := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 53
  rw [←Real.exp_nat_mul] at he
  have h := (Real.log_lt_iff_lt_exp (by positivity : 0 < (d:ℝ))).mp hl
  norm_num at he
  exact_mod_cast (show (d:ℝ)<104200000000000000000000 by linarith only [he,h])

private theorem shortLog90 (hd : 0 < d) (hd' : d < 474000000000) : log d < 53 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [exp_one_gt_d9] : (2:ℝ) ≤ exp 1) 53
  rw [←Real.exp_nat_mul] at he
  apply (Real.log_lt_iff_lt_exp (by positivity : 0 < (d:ℝ))).mpr
  norm_num at he
  linarith only [he,show (d:ℝ)<474000000000 by exact_mod_cast hd']

/-- Uniform projection for both orientations. -/
theorem box90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b < d) (hu : 9 ≤ u) :
    b ≤ 498 ∧ u ≤ 1084 ∧ (b*u < 6508 ∨ (b ≤ 132 ∧ u ≤ 75)) ∧
      log d < 53 ∧ d < 104200000000000000000000 := by
  have hb := (box89 H hbd hu).1
  have hd : 5 ≤ d := H.2.2.2.2.2.2.2.2.1
  rcases le_or_gt a c with hac|hca
  · obtain ⟨hb',hd',hu',_⟩ := direct89 H hbd hac
    have hl := shortLog90 (show 0<d by omega) (by omega)
    refine ⟨hb,by omega,?_,hl,rounded90 (by omega) hl⟩
    rcases le_or_gt u 75 with h|h
    · exact Or.inr ⟨hb',h⟩
    · exact Or.inl (directTail90 H hbd hac h)
  rcases le_or_gt p 970000000000000 with hmax|hpmin
  · obtain ⟨_,_,_,hp,hu',hd'⟩ := smCut90 H hca (hmax.trans (by decide))
    have hl := shortLog90 (by omega) hd'
    exact ⟨hb,by omega,Or.inl (by omega),hl,rounded90 (by omega) hl⟩
  obtain ⟨hp,hu',hl⟩ := large90 H hpmin hca
  exact ⟨hb,hu',Or.inl hp,hl,rounded90 (by omega) hl⟩

end Stage90
#print axioms Stage90.directTail90
#print axioms Stage90.rounded90
#print axioms Stage90.box90
