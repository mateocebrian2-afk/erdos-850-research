import Caps80
import Infinite80

namespace Stage81
open Stage77 Stage78 Stage79 Stage80 Cubic850 Real
set_option maxHeartbeats 2600000

private theorem high81 {v : ℝ} (hv : 40 ≤ v) :
    1000*v^2 < target80 v := by
  have H := large80 (v:=0.9*v) (by linarith)
  have he : (16:ℝ) ≤ exp (0.1*v) := by
    calc
      (16:ℝ) = 2^4 := by norm_num
      _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ ≤ exp (0.1*v) := by rw [←Real.exp_nat_mul,exp_le_exp]; push_cast; linarith
  have hh := mul_le_mul H he (by norm_num) (exp_pos _).le
  unfold target80 at hh ⊢
  rw [←exp_add,show 0.9*v-4+0.1*v=v-4 by ring] at hh
  nlinarith only [hh,show 0<v^2 by nlinarith only [hv]]

/-- At w ≥ 450 there is enough depth for at least 1000 paired rows.
    Neither branch needs an external logarithmic forms result. -/
theorem depth81 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hw : 450≤w) : 2000*b≤d := by
  obtain ⟨v,hb,ht,he',_⟩ := window77 h hpmin hca
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hev := mul_right_cancel₀ hp0.ne' (he'.trans he.symm)
  subst v
  have hD : 1000*w < (d:ℝ) := by
    rcases le_total w 1642 with hlow|hhigh
    · obtain ⟨L,hL,hcost,P⟩ := plan450v31 t w hw hlow ht
      have hh := (forced80 h hpmin hca (by linarith) he hL P).2
      linarith only [hh,hcost,hlow]
    · have h40 : 40 ≤ √w :=
        (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      have hh := high81 h40
      rw [Real.sq_sqrt (by linarith : 0≤w)] at hh
      linarith only [hh,(growth80 h hpmin hca he (by linarith)).2,hw]
  exact_mod_cast (show 2000*(b:ℝ) ≤ d by linarith only [hb,hD])

theorem choose81 (b d : ℕ) (hb : 6≤b) (hd : 2000*b≤d) :
    ∃ m : ℕ, 1000≤m ∧ d≤(2*m+1)*b ∧ 2*m*b<d+b ∧ 3*m+2<d := by
  let m := (d+b-1)/(2*b)
  have hb' : 0<2*b := by omega
  have h1 : m*(2*b) ≤ d+b-1 := Nat.div_mul_le_self _ _
  have h2 : d+b-1 < (m+1)*(2*b) := by
    rw [mul_comm (m+1)]
    exact Nat.lt_mul_div_succ _ hb'
  have hm : 1000≤m := (Nat.le_div_iff_mul_le hb').mpr (by omega)
  have h3 := Nat.mul_le_mul_left m hb
  have h4 : m*(2*b)+1 ≤ d+b := by omega
  have h5 : d+b ≤ (m+1)*(2*b) := by omega
  refine ⟨m,hm,?_,?_,?_⟩ <;> nlinarith only [h4,h5,h3,hd,hb,hm]

end Stage81

#print axioms Stage81.depth81
#print axioms Stage81.choose81
