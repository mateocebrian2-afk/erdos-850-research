import Gap79
import Spacing79

namespace Stage79
open Cubic850
set_option maxHeartbeats 2400000

/-- No common exponent b is assumed. The common prime determines b. -/
theorem distance79 {p q a b c d t u r q' a' b' c' d' t' u' r' : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (h' : (p,q',a',b',c',d',t',u',r') ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hca' : c'<a') (ha : a<a') :
    b=b' ∧ 2666466000*p^(b-1)<2^(a'-a) := by
  have he := (valuations79 h hpmin hca).1.symm.trans (valuations79 h' hpmin hca').1
  subst b'
  have ht := (shift79 h hpmin hca).2.1
  have ht' := (shift79 h' hpmin hca').2.1
  have htu := separation79 h hpmin hca
  have htu' := separation79 h' hpmin hca'
  have ht0 : t<p := (show t≤(670*t)^2 by nlinarith).trans_lt ht
  have ht0' : t'<p := (show t'≤(670*t')^2 by nlinarith).trans_lt ht'
  obtain ⟨hd,hcop,hx⟩ := gapInputs79 h hca
  obtain ⟨hd',hcop',hx'⟩ := gapInputs79 h' hca'
  obtain ⟨hp,_,h5,_,_,_,h6,hb,_,_,hu,ho,_,_,hy⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hu',_,_,_,hy'⟩ := h'
  have hs := inverseSpacing79 p b a a' q q' c c' d d' t t' u u' 2666466000 hp h5
    (Nat.le_of_dvd hb h6) ha hd hd' (by omega) (by omega) ho (by omega) (by omega)
    ht0 ht0' hcop hcop' hx hx' hy hy' hpmin (cross79 ht ht' htu') (cross79 ht' ht htu)
  refine ⟨rfl, Nat.lt_of_mul_lt_mul_left (a:=p) ?_⟩
  rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel hb]
  exact hs

end Stage79

#print axioms Stage79.distance79
