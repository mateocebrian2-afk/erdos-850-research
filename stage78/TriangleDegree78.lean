import Triangle78
import Growth78
import Result77

namespace Stage78
open Real Cubic850
set_option maxHeartbeats 2400000

/-- Here y=log(1+2^a p^b), z=log(3^((t-u)/2)), P=log p.
    The weaker precision d<9b would already give a contradiction. -/
theorem triangleCombine78 {b d y z P : ℝ} (hb : 6≤b) (hp : 0<P)
    (hy : 67*b*P < 40*y) (hz : b*P≤z)
    (hd : 1.96*z + 3*y < d*P + P/49)
    (h : min (9*b) d * P ≤ 0.4*P + 3*max y z) :
    2181*b < 200*d+57 := by
  apply lt_of_mul_lt_mul_right _ hp.le
  have hb' := mul_le_mul_of_nonneg_right hb hp.le
  rcases le_total (9*b) d with hm|hm
  · rw [min_eq_left hm] at h
    rcases le_total y z with H|H
    · rw [max_eq_right H] at h
      linarith only [h,hd,hy,hp]
    · rw [max_eq_left H] at h
      linarith only [h,hd,hz,hb',hp]
  · rw [min_eq_right hm] at h
    have hm' := mul_le_mul_of_nonneg_right hm hp.le
    rcases le_total y z with H|H
    · rw [max_eq_right H] at h
      linarith only [h,hd,hy,hm',hb',hp]
    · rw [max_eq_left H] at h
      linarith only [h,hd,hz,hb',hp]

theorem triangleDegree78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu3 : u=3) :
    2181*b < 200*d+57 := by
  have ha' := Stage77.inverse77 h hpmin hca (by omega)
  have hc' := absorption78 h hpmin hca
  have hcopy := h
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  obtain ⟨_,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  have hbd' : b ≤ d := by rw [add_mul] at hbd; omega
  have hs := triangleMin78 hcopy hu3 hbd'
  obtain ⟨_,_,_,_,_,hto,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  obtain ⟨hr1,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [min_eq_left hbd',Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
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
  let Z : ℝ := 3^((t-u)/2)
  have hz0 : 0<Z := by unfold Z; positivity
  have hZ : (b:ℝ)*log p ≤ log Z := by
    rw [←Real.log_pow]
    exact log_le_log (by positivity) (show (p:ℝ)^b≤Z by unfold Z; exact_mod_cast hhalf.le)
  have heven : Even (t-u) := by
    rcases hto with ⟨m,hm⟩
    rcases ho with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  have hCeq : log C = 2*log Z := by
    have hC2 : C=Z^2 := by
      unfold Z C
      rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp heven)]
    rw [hC2,Real.log_pow]; norm_num
  have hD' : 1.96*log Z+3*log Y < (d:ℝ)*log p + log p/49 := by
    rw [hu3, hCeq] at hD
    push_cast at hD
    linarith only [hD]
  have hS : min (9*(b:ℝ)) d * log p ≤ 0.4*log p + 3*max (log Y) (log Z) := by
    have hpow : (742612:ℕ)^5 ≤ p^2 :=
      (by decide : (742612:ℕ)^5 ≤ 970000000000000^2).trans (Nat.pow_le_pow_left hpmin.le _)
    have hK := log_le_log (by positivity : 0<(742612:ℝ)^5)
      (show (742612:ℝ)^5≤ (p:ℝ)^2 by exact_mod_cast hpow)
    rw [Real.log_pow,Real.log_pow] at hK
    push_cast at hK
    have H := log_le_log (by positivity : 0<(p:ℝ)^min (9*b) d)
      (show (p:ℝ)^min (9*b) d ≤ 742612*(max Y Z)^3 by unfold Y Z; exact_mod_cast hs)
    have hmax : log (max Y Z) = max (log Y) (log Z) := by
      rcases le_total Y Z with H'|H'
      · rw [max_eq_right H',max_eq_right (log_le_log hy0 H')]
      · rw [max_eq_left H',max_eq_left (log_le_log hz0 H')]
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,hmax] at H
    push_cast at H
    linarith only [H,hK]
  exact_mod_cast triangleCombine78 (by exact_mod_cast hb6) hpl hY hZ hD' hS

theorem triangleSixThree78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : b=6) (hu : u=3) :
    67≤d := by
  have H := triangleDegree78 h hpmin hca hu
  rw [hb] at H
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb0,hd,hr,hu0,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,_,_,hd6,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb0 (by omega) hr hu0 ho ht hx hy
  omega

end Stage78
#print axioms Stage78.triangleCombine78
#print axioms Stage78.triangleDegree78
#print axioms Stage78.triangleSixThree78
