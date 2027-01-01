import Close75
namespace Stage75
open Cubic850
set_option maxHeartbeats 1500000

/-- Absorb 2^c into a small part of 3^T. -/
theorem absorb75 (T : ℕ) (hT : 350 ≤ T) : (4*T)^50 ≤ 3^T := by
  have H (m : ℕ) (hm : 7 ≤ m) : 200*(m+1) ≤ 3^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hm := H (T/50) (by omega)
  calc
    _ ≤ (3^(T/50))^50 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 3^T := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A parametric lower bound on d from any established binary height. -/
theorem transfer75 {p q a b c d t u r e : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (he : p^e<2^a) :
    50*(b+e)*u + 98*b < 50*d := by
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
  have hp0 := hp.pos
  have HS : p^((b+e)*u)*3^(t-u) < p^d * 2^c := by
    apply lt_of_le_of_lt _ hprod
    rw [add_mul,pow_add,Nat.mul_comm b u,pow_mul p e u]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he.le _))
  have H := Nat.pow_lt_pow_left HS (by decide : (50:ℕ)≠0)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul p d] at H
  have H' := H.trans_le (Nat.mul_le_mul_left _ h2T)
  rw [show (3^(t-u):ℕ)^50 = (3^(t-u))^49 * 3^(t-u) by rw [←pow_succ],←mul_assoc] at H'
  have H'' := Nat.lt_of_mul_lt_mul_right H'
  apply (Nat.pow_lt_pow_iff_right hp.one_lt).mp
  rw [show 50*(b+e)*u+98*b = (b+e)*u*50 + 2*b*49 by ring,
      Nat.mul_comm 50 d,pow_add,pow_mul p (2*b) 49]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 49)).trans_lt H''

theorem exponent75 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    (75*u+98)*b < 50*d := by
  have H := transfer75 h hpmin hca (inverse75 h hpmin hca hu15)
  have hd : 6∣b := h.2.2.2.2.2.2.1
  have hh : b/2*2=b := Nat.div_mul_cancel (dvd_trans (by decide : 2∣6) hd)
  rw [show 50*(b+b/2)*u+98*b=(75*u+98)*b by
        have h1 := congrArg (fun x : ℕ => 25*x*u) hh
        dsimp at h1
        nlinarith only [h1]] at H
  exact H

end Stage75
#print axioms Stage75.absorb75
#print axioms Stage75.transfer75
#print axioms Stage75.exponent75
