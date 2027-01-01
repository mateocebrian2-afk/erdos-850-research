import Main79

namespace Stage79
open Cubic850 Stage77 Real
set_option maxHeartbeats 2400000

theorem separation79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) : 33*u < t := by
  obtain ⟨w,_,htw,he,_⟩ := window77 h hpmin hca
  have H := product79 h hpmin hca
  obtain ⟨hp,_,_,_,_,_,h6,hb,_,_,_,_,ht,_⟩ := h
  have hp0 : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hbu : (b:ℝ)*u < 5.48*w := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    rw [mul_assoc (5.48:ℝ) w,he]
    exact H
  have hb' : (6:ℝ)≤b := by exact_mod_cast Nat.le_of_dvd hb h6
  have H' := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) u)
  exact_mod_cast (show 33*(u:ℝ)<t by linarith only [H',hbu,htw,Nat.cast_nonneg (α:=ℝ) u])

theorem cross79 {p t u v s : ℕ}
    (ht : (670*t)^2 < p) (hv : (670*v)^2 < p) (hs : 33*s < v) :
    2666466000*(t-u)*s < 180*p := by
  let m := max t v
  have H : (670*m)^2 < p := by
    unfold m
    rcases le_total t v with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  calc
    _ = 180*(670*(t-u))*(670*(33*s)) := by ring
    _ ≤ 180*(670*m)*(670*m) := by
      have ht' : t-u ≤ m := (Nat.sub_le _ _).trans (le_max_left _ _)
      have hs' : 33*s ≤ m := hs.le.trans (le_max_right _ _)
      gcongr
    _ = 180*(670*m)^2 := by ring
    _ < 180*p := by omega

theorem gapInputs79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c<a) :
    3*b≤d ∧ (t-u).Coprime u ∧ 2^a*p^b+1=3*q := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨hr1,_,_,hcop,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  exact ⟨(Nat.mul_le_mul_right b (show 3≤u+2 by omega)).trans hbd.le,
    (Nat.coprime_sub_self_left (by omega)).mpr hcop,hx⟩

end Stage79
