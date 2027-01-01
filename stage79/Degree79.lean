import Compare79
import Variable79
import Inputs79
import Ratio79
import Sharp79

namespace Stage79
open Cubic850 Stage77 Real
set_option maxHeartbeats 1500000

theorem short79 {p q a b c d t u r l : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu : u<2*l) :
    (b:ℝ)*u*log p < l*((t:ℝ)*log 3) := by
  obtain ⟨w,hw,_,he,_⟩ := window77 h hpmin hca
  obtain ⟨hp,_,_,_,_,_,_,hb,_⟩ := h
  have H := mul_lt_mul_of_pos_left (show (u:ℝ)<2*l by exact_mod_cast hu)
    (show (0:ℝ)<b by positivity)
  have H' := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) l)
  have H'' : (b:ℝ)*u < l*w := by linarith only [H,H']
  rw [←he,←mul_assoc]
  exact mul_lt_mul_of_pos_right H'' (log_pos (by exact_mod_cast hp.one_lt))

/-- The direct binary bound crosses the real growth bound below p. -/
theorem degree79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) : d<p := by
  by_contra! hdp
  exact compare79 h hpmin hca hdp
    (variableAll79 h hca (primeLog79 hpmin))

/-- The second rectangle now works without an external logarithm bound. -/
theorem improved79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    (b:ℝ)*u*log p < 5.87*((t:ℝ)*log 3) := by
  have hd' := degree79 h hpmin hca
  obtain ⟨hbd,hdx,hy,hx,heq,hX,hY⟩ := inputs79 h hca hd'
  have hcopy := h
  obtain ⟨hp,_,_,_,_,_,h6,hb,hd,_,_,ho,ht,_⟩ := h
  have hpos : 0 < (t:ℝ)*log 3 :=
    mul_pos (by exact_mod_cast (show 0<t by omega)) (log_pos (by norm_num))
  rcases lt_or_ge u 11 with hsmall|hu
  · have H := short79 (l:=5) hcopy hpmin hca (by obtain ⟨k,hk⟩ := ho; omega)
    push_cast at H
    linarith only [H,hpos]
  by_contra! hbad
  have hlog := Real.log_le_log (show (0:ℝ)<d by exact_mod_cast (show 0<d by omega))
    (show (d:ℝ)≤p by exact_mod_cast hd'.le)
  obtain ⟨hr,hru,hdepth,hK,hs⟩ := sharp79 u b d (log ((2^a*p^b+1:ℕ):ℝ))
    (log ((3^(t-u):ℕ):ℝ)) (log p) hu (Nat.le_of_dvd hb h6) hbd (primeLog79 hpmin)
    hX (by linarith only [hbad,hY]) hlog
  exact obstruction79 p b d u _ _ _ _ hp hb hr (even_two_mul _) hru hdepth
    (hK.trans hdx) hy hx heq hs

theorem uSmall79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    (u:ℝ)*log p < (t:ℝ)*log 3 := by
  have H := improved79 h hpmin hca
  obtain ⟨hp,_,_,_,_,_,h6,hb,_,_,_,_,ht,_⟩ := h
  have hp0 : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hb' : (6:ℝ)≤b := by exact_mod_cast Nat.le_of_dvd hb h6
  have H' := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) u)
  have hpos : 0 < (t:ℝ)*log 3 :=
    mul_pos (by exact_mod_cast (show 0<t by omega)) (log_pos (by norm_num))
  linarith only [H,hpos,mul_le_mul_of_nonneg_right H' hp0.le]

/-- A fixed power saving below p. -/
theorem gap79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) : log d < 0.83*log p :=
  ratio79 h hpmin hca (uSmall79 h hpmin hca) (variableAll79 h hca (primeLog79 hpmin))

end Stage79

#print axioms Stage79.gap79

#print axioms Stage79.degree79
#print axioms Stage79.improved79
#print axioms Stage79.uSmall79
