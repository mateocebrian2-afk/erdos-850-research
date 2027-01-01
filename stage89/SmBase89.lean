import SmHeight89
import SmVar89
import Lower87

namespace Stage89
open Cubic850 Real Stage80
set_option maxHeartbeats 2000000

/-- Uniform height, shift and logarithm bounds. In the last implication
    there is no restriction on the determinant parameter L except feasibility. -/
theorem smBase89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a) (hmax : p ≤ 3^32) :
    let w := (t:ℝ)*log 3/log p
    2*(b:ℝ) ≤ w ∧ w < 6250 ∧ 9*w ≤ t ∧ (t:ℝ) ≤ 32*w ∧ t < 200000 ∧
      log d < 39 ∧ (d:ℝ) < 761000000000000 ∧
      (300 ≤ t → (d:ℝ) < 38025*(u:ℝ)*t) ∧
      ∀ L : ℝ, 1 ≤ L → feasible80 t w L → (L-1)*w < d := by
  have H' := H
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H'
  obtain ⟨hbin,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [add_mul] at hbd
  rw [min_eq_left (show b≤d by omega),Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  have h3 : p^(2*b) ≤ 3^t := by
    rw [Nat.mul_comm 2 b,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  let w := (t:ℝ)*log 3/log p
  have h14 : 1.4*log 3 ≤ log p := by
    have h' : (3:ℝ)^7 ≤ (p:ℝ)^5 := (show (3:ℝ)^7 ≤ 5^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h5) _)
    have h'' := log_le_log (by norm_num : (0:ℝ) < 3^7) h'
    rw [Real.log_pow,Real.log_pow] at h''
    push_cast at h''
    linarith only [h'']
  have hP : 1 ≤ log p := by linarith only [h14,Cubic850.Dir23.logThree.1]
  have h32 : log p ≤ 32*log 3 := by
    have hhi := log_le_log (show (0:ℝ)<p by exact_mod_cast hp.pos)
      (by exact_mod_cast hmax : (p:ℝ) ≤ 3^32)
    rw [Real.log_pow] at hhi
    simpa using hhi
  have h36 : log p ≤ 36 := by linarith only [h32,Cubic850.Dir23.logThree.2]
  have pp := hp.pos
  have hp0 : 0<(p:ℝ) := by positivity
  have hpl : 0 < log p := by linarith only [hP]
  have h3p : 0 < log 3 := by positivity
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hw : 2*(b:ℝ) ≤ w := by
    have hL := log_le_log (by positivity : 0<(p:ℝ)^(2*b))
      (show (p:ℝ)^(2*b)≤(3:ℝ)^t by exact_mod_cast h3)
    rw [Real.log_pow,Real.log_pow] at hL
    push_cast at hL
    exact (le_div_iff₀ hpl).mpr hL
  have hw0 : 0<w := lt_of_lt_of_le (by positivity) hw
  have htw : 1.4*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h14 hw0.le]
  have hwt : (t:ℝ)≤32*w := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h32 hw0.le]
  have htwo : 2^c < 3^t := by
    have hg (l : ℕ) (hl : 2 ≤ l) : 4*l < 3^l := by
      induction l,hl using Nat.le_induction with
      | base => decide
      | succ l hl ih => rw [pow_succ]; omega
    exact hbin.trans_lt ((Nat.mul_le_mul_left 4 (Nat.sub_le t u)).trans_lt (hg t (by omega)))
  have htwo' := log_lt_log (by positivity : 0<(2:ℝ)^c)
    (by exact_mod_cast htwo : (2:ℝ)^c<3^t)
  rw [Real.log_pow,Real.log_pow] at htwo'
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^u := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
    have hh := Nat.mul_le_mul_left (3^t) hqu
    rw [←hy] at hh
    have ht' : 0<(3:Nat)^t := by positivity
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast (show 3^t<2^c*p^d by omega))
  have hl (L : ℝ) (hL : 1≤L) (hplan : feasible80 t w L) : (L-1)*w < d := by
    have hbig := noPlan80 H hw0 he hYlow hL hplan
    rw [mul_assoc,←he] at hbig
    apply lt_of_mul_lt_mul_right _ hpl.le
    linarith only [hbig,he,htwo']
  let Y := max 29 (log ((d:ℝ)*log p))
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have htu : 2*(u:ℝ) < t := by exact_mod_cast ht
  have hup : w < 6250 := by
    by_contra! h
    have hcub := one_le_pow₀ (show 1 ≤ w by linarith only [h]) (n:=3)
    have hbig := hl (32*w^3) (by linarith only [hcub]) (Stage85.reuse85 h htw)
    have ht300 : 300 ≤ t := by exact_mod_cast (show (300:ℝ) ≤ t by linarith only [h,htw])
    have hv := variableRaw89 H hca le_rfl ht300 hP
    change (d:ℝ)<25*Y^2*(u:ℝ)*t at hv
    have hprod := mul_le_mul (show (u:ℝ) ≤ 16*w by linarith only [htu,hwt])
      hwt (by positivity) (by positivity)
    apply smLarge89 hP h36 hd0 h _ hbig
    change (d:ℝ) < 12800*Y^2*w^2
    linarith only [hv,mul_le_mul_of_nonneg_left hprod (sq_nonneg Y)]
  have h40 := Stage87.floor87 H hup he
  have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
    (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans h40) : (3:ℝ)^9 ≤ p)
  rw [Real.log_pow] at h9
  push_cast at h9
  have h9t : 9*w ≤ t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
  have ht2 : t < 200000 := by exact_mod_cast (show (t:ℝ)<200000 by linarith only [hwt,hup])
  have hv := variableRaw89 H hca (le_max_left t 300) (le_max_right t 300) hP
  change (d:ℝ)<25*Y^2*(u:ℝ)*(max t 300:ℕ) at hv
  have hprod : (u:ℝ)*(max t 300:ℕ) ≤ 100000*200000 :=
    mul_le_mul (by exact_mod_cast (show u≤100000 by omega))
      (by exact_mod_cast (show max t 300≤200000 by omega)) (by positivity) (by norm_num)
  have hh : (d:ℝ)<500000000000*Y^2 := by
    linarith only [hv,mul_le_mul_of_nonneg_left hprod (sq_nonneg Y)]
  have hY : Y<39 := smLog89 hP h36 hd0 hh
  have hY2 := pow_le_pow_left₀
    (show 0 ≤ Y from (by norm_num : (0:ℝ)≤29).trans (le_max_left _ _)) hY.le 2
  refine ⟨hw,hup,h9t,hwt,ht2,?_,?_,?_,hl⟩
  · have hh' := log_le_log hd0 (show (d:ℝ) ≤ (d:ℝ)*log p from le_mul_of_one_le_right hd0.le hP)
    exact (hh'.trans (le_max_right _ _)).trans_lt hY
  · linarith only [hh,hY2]
  · intro ht300
    rw [max_eq_left ht300] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hY2 (show 0≤(u:ℝ)*t by positivity)]

end Stage89
#print axioms Stage89.smBase89
