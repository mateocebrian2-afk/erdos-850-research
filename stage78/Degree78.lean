import Swap78
import Growth78
import Result77

namespace Stage78
open Real Cubic850
set_option maxHeartbeats 2400000

/-- Write y = log(1+2^a p^b), z = log(3^(t-u)), P = log p.
    This is the final linear comparison after the reversed Padé test. -/
theorem combine78 {u b d y z P : ℝ} (hb : 6≤b) (hu : 3≤u) (hp : 0<P)
    (hy : 67*b*P < 40*y)
    (hd : 0.98*z + u*y < d*P + P/49)
    (h : 8*b*P ≤ P/2+z+max (2*y) z) :
    (335*u+784)*b < 200*d+54 := by
  apply lt_of_mul_lt_mul_right _ hp.le
  have hb' := mul_le_mul_of_nonneg_right hb hp.le
  rcases le_total (2*y) z with H|H
  · rw [max_eq_right H] at h
    linarith only [hd,h,hp,mul_lt_mul_of_pos_left hy (show 0<u by linarith)]
  · rw [max_eq_left H] at h
    linarith only [hd,h,hp,hb',mul_lt_mul_of_pos_left hy (show 0<u-1.96 by linarith)]

theorem degreeFromSwap78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hs : p^(8*b) ≤ 25000000 * (3^(t-u)) * max ((2^a*p^b+1)^2) (3^(t-u))) :
    (335*u+784)*b < 200*d+54 := by
  have ha' := Stage77.inverse77 h hpmin hca hu15
  have hc' := absorption78 h hpmin hca
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  obtain ⟨hr1,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  let Y : ℝ := 2^a*(p:ℝ)^b+1
  let C : ℝ := 3^(t-u)
  have hy0 : 0<Y := by unfold Y; positivity
  have hC : 0<C := by unfold C; positivity
  have hY : 67*(b:ℝ)*log p < 40*log Y := by
    have H := log_lt_log (by positivity : 0<(p:ℝ)^(27*b))
      (show (p:ℝ)^(27*b)<(2^a)^40 by exact_mod_cast ha')
    rw [Real.log_pow,Real.log_pow] at H
    push_cast at H
    have hy' := log_lt_log (by positivity : 0<(2:ℝ)^a*(p:ℝ)^b)
      (show (2:ℝ)^a*(p:ℝ)^b<Y by unfold Y; linarith)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow (p:ℝ)] at hy'
    linarith only [H,hy']
  have h2 : log 2 ≤ log p/49 := by
    have H := log_le_log (by positivity : 0<(2:ℝ)^49)
      (show (2:ℝ)^49 ≤ p by exact_mod_cast (show (2:ℕ)^49≤p by omega))
    rw [Real.log_pow] at H
    push_cast at H
    linarith only [H]
  have hD : 0.98*log C+(u:ℝ)*log Y < (d:ℝ)*log p + log p/49 := by
    have hNat : 3^(t-u)*(2^a*p^b+1)^u < 2*(2^c*p^d) := by
      rw [hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u≤t),←hy]
      have hB : 1<(2:ℕ)^c*p^d := one_lt_mul_of_lt_of_le
        (Nat.one_lt_pow (by omega) (by decide)) (by have := hp.pos; exact Nat.one_le_pow _ _ this)
      omega
    have H := log_lt_log (by positivity : 0<C*Y^u)
      (show C*Y^u < 2*(2^c*(p:ℝ)^d) by unfold C Y; exact_mod_cast hNat)
    rw [Real.log_mul hC.ne' (by positivity),Real.log_pow,Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at H
    have E : log C=((t-u:ℕ):ℝ)*log 3 := Real.log_pow _ _
    linarith only [hc',h2,H,E]
  have hS : 8*(b:ℝ)*log p ≤ log p/2 + log C + max (2*log Y) (log C) := by
    have hK := log_le_log (by positivity : 0<(25000000:ℝ)^2)
      (show (25000000:ℝ)^2≤p by exact_mod_cast (show (25000000:ℕ)^2≤p by omega))
    rw [Real.log_pow] at hK
    push_cast at hK
    have H := log_le_log (by positivity : 0<(p:ℝ)^(8*b))
      (show (p:ℝ)^(8*b)≤25000000*C*max (Y^2) C by unfold C Y; exact_mod_cast hs)
    have hmax : log (max (Y^2) C) = max (2*log Y) (log C) := by
      have hY2 : log (Y^2)=2*log Y := by rw [Real.log_pow]; norm_num
      rw [←hY2]
      rcases le_total (Y^2) C with H'|H'
      · rw [max_eq_right H',max_eq_right (log_le_log (by positivity) H')]
      · rw [max_eq_left H',max_eq_left (log_le_log hC H')]
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hC.ne',hmax] at H
    push_cast at H
    linarith only [H,hK]
  exact_mod_cast combine78 (by exact_mod_cast hb6) (by exact_mod_cast hu) hpl hY hD hS

theorem degree78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    (335*u+784)*b < 200*d+54 :=
  degreeFromSwap78 h hpmin hca hu15 (padeSwap78 h hpmin hca hu15)

theorem sixThree78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : b=6) (hu : u=3) :
    55≤d := by
  have H := degree78 h hpmin hca (by omega)
  rw [hu,hb] at H
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb0,hd,hr,hu0,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,_,_,hd6,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb0 (by omega) hr hu0 ho ht hx hy
  omega

end Stage78
#print axioms Stage78.degreeFromSwap78
#print axioms Stage78.degree78
#print axioms Stage78.sixThree78
