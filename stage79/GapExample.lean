import Interval79
namespace Stage79
open Cubic850
set_option exponentiation.threshold 300

theorem minimumGap79 {p q a b c d t u r q' a' b' c' d' t' u' r' : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (h' : (p,q',a',b',c',d',t',u',r') ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hca' : c'<a') (ha : a<a') :
    281 ≤ a'-a := by
  have H := (distance79 h h' hpmin hca hca' ha).2
  obtain ⟨hp,_,_,_,_,_,h6,hb,_⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  have h5 : 970000000000000^5 ≤ p^(b-1) :=
    (Nat.pow_le_pow_left hpmin.le 5).trans (Nat.pow_le_pow_right hp.pos (by omega))
  have hl : (2:ℕ)^280 < 2666466000*970000000000000^5 := by decide +kernel
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (hl.trans_le (Nat.mul_le_mul_left _ h5) |>.trans H)

end Stage79

#print axioms Stage79.minimumGap79
