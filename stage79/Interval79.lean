import Distance79
import Unique79

namespace Stage79
open Cubic850
set_option maxHeartbeats 1500000

/-- At fixed p a multiplicative interval in the binary height contains
    at most one tuple. The comparison only assumes a ≤ a' to orient it. -/
theorem interval79 {p q a b c d t u r q' a' b' c' d' t' u' r' : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (h' : (p,q',a',b',c',d',t',u',r') ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hca' : c'<a') (ha : a≤a')
    (hwidth : 2^a' ≤ 2666466000*p^(b-1)*2^a) :
    (p,q,a,b,c,d,t,u,r) = (p,q',a',b',c',d',t',u',r') := by
  rcases ha.eq_or_lt with he|hl
  · subst a'
    obtain ⟨hb,hq,ht,hu,hc,hd,hr⟩ := unique79 h h' hpmin hca hca'
    rw [hb,hq,ht,hu,hc,hd,hr]
  · have H := Nat.mul_lt_mul_of_pos_right (distance79 h h' hpmin hca hca' hl).2
      (show 0<2^a by positivity)
    rw [←pow_add,Nat.sub_add_cancel hl.le] at H
    exact (hwidth.not_gt H).elim

end Stage79

#print axioms Stage79.interval79
