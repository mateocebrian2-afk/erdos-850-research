import Sign83
import Square83
import Factor83
import Reciprocity83
import Extremos21

namespace Stage83
open Cubic850
set_option maxHeartbeats 2600000

/-- Abstract contradiction for the signed half-period. No primality
    assumption on the second factor A is necessary. -/
theorem signedExclusion83 {p a b d T u : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (ha : 5≤a) (hao : Odd a) (hb : 0<b) (hb2 : Even b)
    (hd : b<d) (hdo : Odd d) (ht : T%8=6) (hu : Odd u)
    (hs : p^b ∣ 3^(T/2)+1)
    (he : 3^T*(1+2^a*p^b)^u=8*p^d+1) : False := by
  obtain ⟨hK,hplus,hY⟩ := square83 ha ht hu hs he
  obtain ⟨A,D,_,_,hA,_,hm,hn⟩ := factor83 hp hp4 ha hb hb2 hd rfl hK hplus hY
  have hd' := Nat.odd_iff.mp hdo
  have ha' := Nat.odd_iff.mp hao
  have hb' := Nat.even_iff.mp hb2
  exact reciprocity83 hp hp4 hA (Nat.odd_iff.mpr (by omega))
    (Nat.even_iff.mpr (by omega)) hm hn

/-- No tuple in the inverse family can have shift 6 modulo 8.
    The two primes are subject only to the defining family bounds. -/
theorem noSix83 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c<a) : (t-u)%8 ≠ 6 := by
  intro ht
  obtain ⟨hc3,hp4,hs⟩ := sign83 H hca ht
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
  obtain ⟨hr1,hdo,_,_,ha5,hao,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  have hd' := (extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho htu hx hy hca).2.1
  have hbd : b<d := (Nat.le_mul_of_pos_left b (by omega : 0<u+2)).trans_lt hd'
  rw [hr1,pow_one,add_comm] at hx
  rw [hc3] at hy
  apply signedExclusion83 hp hp4 ha5 hao hb (Nat.even_iff.mpr (by omega)) hbd hdo ht ho hs
  rw [hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega),←hy]
  rfl

end Stage83
#print axioms Stage83.signedExclusion83
#print axioms Stage83.noSix83
