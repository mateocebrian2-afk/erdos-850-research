import Exponent75

namespace Stage77
open Cubic850 Stage75
set_option maxHeartbeats 1500000

/-- Transfer a lower bound for a positive power of the full product to d.
The absorption of the binary factor precedes the final M-th power. -/
theorem transfer77 {p q a b c d t u r E M : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hM : 0<M)
    (he : p^E<((2^a)^u * p^(b*u))^M) :
    50*E + 98*b*M < 50*d*M := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  obtain ⟨h2,hbd,hsharp⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  have hbd' : b ≤ d := by rw [add_mul] at hbd; omega
  rw [min_eq_left hbd',Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  have h3 : p^(2*b) ≤ 3^(t-u) := by
    rw [Nat.mul_comm 2 b,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have hT : 350 ≤ t-u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<(3:ℕ))).mp
    calc
      _ ≤ 3^(31*(2*b)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ p^(2*b) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left ((by decide : 3^31≤970000000000000).trans hpmin.le) _
      _ ≤ _ := h3
  have h2T := (Nat.pow_le_pow_left h2 50).trans (absorb75 _ hT)
  have hcua : c ≤ u*a := hca.le.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hprod : p^(u*b) * (2^a)^u * 3^(t-u) < p^d * 2^c := by
    have H := Nat.mul_lt_mul_of_pos_right hsharp (by positivity : 0<(2:ℕ)^c)
    rw [←pow_mul,Nat.mul_comm a u,←Nat.sub_add_cancel hcua,pow_add]
    convert H using 1; ac_rfl

  let X := (2^a)^u * p^(b*u)
  have HS : X * 3^(t-u) < p^d * 2^c := by
    unfold X
    rw [Nat.mul_comm b u, Nat.mul_comm ((2^a)^u)]
    exact hprod
  have H := Nat.pow_lt_pow_left HS (by decide : (50:ℕ)≠0)
  rw [mul_pow X (3^(t-u)),mul_pow (p^d) (2^c),←pow_mul p d] at H
  have H' := H.trans_le (Nat.mul_le_mul_left _ h2T)
  rw [show (3^(t-u):ℕ)^50 = (3^(t-u))^49 * 3^(t-u) by rw [←pow_succ],←mul_assoc] at H'
  have H'' := Nat.pow_lt_pow_left (Nat.lt_of_mul_lt_mul_right H') hM.ne'
  rw [mul_pow,←pow_mul X 50 M,Nat.mul_comm 50 M,pow_mul X M 50,←pow_mul p (d*50)] at H''
  apply (Nat.pow_lt_pow_iff_right hp.one_lt).mp
  rw [show 50*E + 98*b*M = E*50 + 2*b*49*M by ring,
      Nat.mul_comm 50 d,pow_add,pow_mul p E 50,pow_mul p (2*b*49) M,pow_mul p (2*b) 49]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left he.le 50)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 49) M)).trans_lt H''

/-- Specialization to a fractional binary height. -/
theorem fromBinary77 {p q a b c d t u r e M : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hM : 0<M) (he : p^e<(2^a)^M) :
    50*(b*M+e)*u + 98*b*M < 50*d*M := by
  have hp : p.Prime := h.1
  have hp0 := hp.pos
  have hu : 3≤u := h.2.2.2.2.2.2.2.2.2.2.1
  rw [Nat.mul_assoc 50 (b*M+e) u]
  apply transfer77 h hpmin hca hM
  rw [show (b*M+e)*u = e*u+(b*u)*M by ring,pow_add,pow_mul p e u,
      pow_mul p (b*u) M,mul_pow,←pow_mul (2^a) u M,Nat.mul_comm u M,pow_mul (2^a) M u]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left he (by omega)) (by positivity)

end Stage77
#print axioms Stage77.transfer77
#print axioms Stage77.fromBinary77
