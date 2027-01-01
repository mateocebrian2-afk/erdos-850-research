import Obstruction80
import Cost80
import Root80
import Caps80

namespace Stage80
open Cubic850 Real Stage77 Stage78 Stage79
set_option maxHeartbeats 2200000

/-- The signed interpolation itself requires only the three shift
    comparisons. Only the later bound on the shift uses scope80. -/
theorem binaryFromShift80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hu' : u≤21) (ht : (t:ℝ)*log 3 ≤ 1000*log p)
    (ht3 : u=3 → (t:ℝ)*log 3 ≤ 864*log p)
    (ht5 : u=5 → (t:ℝ)*log 3 ≤ 900*log p) : b≤324 := by
  by_contra! hbig
  have hb : 330≤b := by
    obtain ⟨_,_,_,_,_,_,h6,_⟩ := h
    omega
  have hdp := degree79 h hpmin hca
  have hlog := gap79 h hpmin hca
  have hd := deep80 h hpmin hca hb
  obtain ⟨x,z,R,hx,hz,hR,hxR,hzR,hX,hZ⟩ := root80 h hpmin hca
  obtain ⟨hp,_,_,_,_,_,_,_,_,_,hu,ho,_⟩ := h
  have hp0 := hp.pos
  have hz0 : 0 ≤ log (|z|:ℝ) :=
    log_nonneg (by exact_mod_cast (show (1:ℤ)≤|z| by
      have : (0:ℤ)<(p:ℤ)^b := by positivity
      omega))
  obtain ⟨hdepth,hK,hs⟩ := cost80 b d u (log (x:ℝ)) (log (|z|:ℝ)) (log p)
    hb hu hu' ho hd (primeLog79 hpmin) hX hz0 (hZ.trans ht)
    (fun h => hZ.trans (ht3 h)) (fun h => hZ.trans (ht5 h)) hlog.le
  exact obstruction80 p b d u _ x z R hp (by omega) (by omega) hu hdepth hK hdp
    hx hz hR hxR hzR hs

theorem binary80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hm : scope80 p) : b≤324 := by
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  obtain ⟨hg,_,_,h21,h5,h3,_⟩ := limits80 h hpmin hca he hm
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  by_cases hb : b≤324
  · exact hb
  have hbu := productTwelve79 h hpmin hca (by omega)
  rw [←he] at hbu
  have H : (b:ℝ)*u < 4.65*w := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [hbu]
  have hu : u≤21 := by
    have H' := mul_le_mul_of_nonneg_right
      (show (325:ℝ)≤b by exact_mod_cast (show 325≤b by omega)) (Nat.cast_nonneg (α:=ℝ) u)
    exact_mod_cast (show (u:ℝ)≤21 by linarith only [H,H',hg])
  apply binaryFromShift80 h hpmin hca hu
  · rw [←he]; exact mul_le_mul_of_nonneg_right (h21 hu).le hp0.le
  · intro hu3
    rw [←he]; exact mul_le_mul_of_nonneg_right (h3 hu3).le hp0.le
  · intro hu5
    rw [←he]; exact mul_le_mul_of_nonneg_right (h5 hu5.le).le hp0.le

end Stage80

#print axioms Stage80.binaryFromShift80
#print axioms Stage80.binary80
