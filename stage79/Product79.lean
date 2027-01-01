import Broad79
import Degree79
import FinalTest79

namespace Stage79
open Cubic850 Real
set_option maxHeartbeats 1500000

/-- All widths, including b = 6. -/
theorem product79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    (b:ℝ)*u*log p < 5.48*((t:ℝ)*log 3) := by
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
  have hlog := (gap79 hcopy hpmin hca).le
  obtain ⟨hr,hru,hdepth,hK,hs⟩ := finalTest79 u b d (log ((2^a*p^b+1:ℕ):ℝ))
    (log ((3^(t-u):ℕ):ℝ)) (log p) hu (Nat.le_of_dvd hb h6) hbd (primeLog79 hpmin)
    hX (by linarith only [hbad,hY]) hlog
  exact obstruction79 p b d u _ _ _ _ hp hb hr (even_two_mul _) hru hdepth
    (hK.trans hdx) hy hx heq hs

/-- A second choice of width improves the product outside b = 6. -/
theorem productTwelve79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb12 : 12≤b) :
    (b:ℝ)*u*log p < 4.65*((t:ℝ)*log 3) := by
  have hd' := degree79 h hpmin hca
  obtain ⟨hbd,hdx,hy,hx,heq,hX,hY⟩ := inputs79 h hca hd'
  have hcopy := h
  obtain ⟨hp,_,_,_,_,_,h6,hb,hd,_,_,ho,ht,_⟩ := h
  have hpos : 0 < (t:ℝ)*log 3 :=
    mul_pos (by exact_mod_cast (show 0<t by omega)) (log_pos (by norm_num))
  rcases lt_or_ge u 9 with hsmall|hu
  · have H := short79 (l:=4) hcopy hpmin hca (by obtain ⟨k,hk⟩ := ho; omega)
    push_cast at H
    linarith only [H,hpos]
  by_contra! hbad
  have hlog := (gap79 hcopy hpmin hca).le
  obtain ⟨hr,hru,hdepth,hK,hs⟩ := finalTestTwelve79 u b d (log ((2^a*p^b+1:ℕ):ℝ))
    (log ((3^(t-u):ℕ):ℝ)) (log p) hu hb12 hbd (primeLog79 hpmin)
    hX (by linarith only [hbad,hY]) hlog
  exact obstruction79 p b d u _ _ _ _ hp hb hr (even_two_mul _) hru hdepth
    (hK.trans hdx) hy hx heq hs

theorem productBroad79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb500 : 500≤b) :
    (b:ℝ)*u*log p < 4.014*((t:ℝ)*log 3) := by
  have hd' := degree79 h hpmin hca
  obtain ⟨hbd,hdx,hy,hx,heq,hX,hY⟩ := inputs79 h hca hd'
  have hcopy := h
  obtain ⟨hp,_,_,_,_,_,h6,hb,hd,_,_,ho,ht,_⟩ := h
  have hpos : 0 < (t:ℝ)*log 3 :=
    mul_pos (by exact_mod_cast (show 0<t by omega)) (log_pos (by norm_num))
  rcases lt_or_ge u 9 with hsmall|hu
  · have H := short79 (l:=4) hcopy hpmin hca (by obtain ⟨k,hk⟩ := ho; omega)
    push_cast at H
    linarith only [H,hpos]
  by_contra! hbad
  have hlog := (gap79 hcopy hpmin hca).le
  obtain ⟨hr,hru,hdepth,hK,hs⟩ := broad79 u b d (log ((2^a*p^b+1:ℕ):ℝ))
    (log ((3^(t-u):ℕ):ℝ)) (log p) hu hb500 hbd (primeLog79 hpmin)
    hX (by linarith only [hbad,hY]) hlog
  exact obstruction79 p b d u _ _ _ _ hp hb hr (even_two_mul _) hru hdepth
    (hK.trans hdx) hy hx heq hs

end Stage79

#print axioms Stage79.productBroad79

#print axioms Stage79.product79
#print axioms Stage79.productTwelve79
