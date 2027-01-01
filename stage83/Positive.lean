import Close83

namespace Stage83
open Cubic850
set_option maxHeartbeats 1600000

/-- Raw normalization for small d, which lies outside Family850. -/
private theorem shortLocal83 {p q a c d t M : ℕ} (ht : 3≤t) (ho : Odd d)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^3)
    (hm : 0<M) (hdM : 36∣M) :
    Local83 M (a%6) (d%(M/6)) ((c+(M-1)*((a/6)*d))%(M/6)) ((t-3)%M) := by
  rw [add_comm] at hx
  intro l hl hl5 _ hdiv
  letI : Fact l.Prime := ⟨hl⟩
  have h2 : (2:ZMod l)≠0 := by
    exact_mod_cast (show (↑(2:ℕ):ZMod l)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  let y := (2:ZMod l)^(a/6)*p
  have hx' : (1:ZMod l)+2^a*(p:ZMod l)^6=3*q := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) hx
  have hX : 1+2^(a%6)*y^6=3*q := by
    unfold y
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,mul_comm (a/6),Nat.mod_add_div]
    exact hx'
  refine ⟨y,reduceField83 hl5 hdM hdiv (Nat.odd_iff.mp ho) y ?_⟩
  have hY : (2:ZMod l)^c*p^d+1=3^t*(q:ZMod l)^3 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) hy
  rw [hX,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 3≤t),
    ←hY,add_sub_cancel_right,mul_comm 6 d,mul_comm 6 _,pow_mul,pow_mul,←mul_pow]
  have hM : (2:ZMod l)^M=1 := by
    obtain ⟨j,hj⟩ := hdiv
    rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  apply congrArg (fun z : ZMod l => z^6)
  unfold y
  rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,
    show c+(M-1)*(a/6*d)+a/6*d=c+M*(a/6*d) by
      rw [add_assoc, ←Nat.succ_mul,show (M-1).succ=M by omega],
    pow_add,pow_mul,hM,one_pow,mul_one]

/-- The gap theorem for u=3 puts t above 6. For d<5 we have a<c
    and 8 divides t-3, contradicting the same finite residue theorem. -/
theorem noPositiveOfCheck83 {p q a c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^6+1 = 3^r*q) (hy : 2^c*p^d+1 = 3^t*q^3)
    (hs : Check83 665280) : False := by
  obtain ⟨hr1,hod,hot,hcop,ha5,hao,h3a,_,_,_,hgap,h3d,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc (by decide) (by decide) hd hr ht
      (by decide) (by decide) hx hy
  have ht6 : 6<t := by omega
  by_cases hd5 : 5≤d
  · exact noCubicOfCheck83 (p:=p) (q:=q) (a:=a) (c:=c) (d:=d) (t:=t) (r:=r)
      ⟨hp,hq,h5,h11,ha,hc,by decide,by decide,hd5,hr,by decide,by decide,ht6,hx,hy⟩ hs
  obtain ⟨_,_,_,_,_,_,_,_,hpow,hsmall,_⟩ :=
    positive_core hp hq h5 h11 ha hc (by decide) (by decide) hd hr
      (by decide) (by decide) ht6 hx hy
  have h8 : 8∣t-3 := (Nat.pow_dvd_pow 2 (show 3≤min a c-2 by
    have := hsmall (by omega)
    omega)).trans hpow
  rw [hr1,pow_one] at hx
  have H := shortLocal83 (M:=665280) (by omega) hod hx hy (by decide) (by decide)
  have hd3 : ¬3∣d := fun he => by have := h3d he; omega
  have ht3 : ¬3∣t := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hcop.symm
  have := Nat.odd_iff.mp hao
  have := Nat.odd_iff.mp hot
  have := Nat.odd_iff.mp hod
  have hh := hs _ _ _ _ (by omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (by omega) (by omega) (by omega) (by omega) H
  omega

theorem noPositive83 {p q a c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^6+1 = 3^r*q) (hy : 2^c*p^d+1 = 3^t*q^3) : False :=
  noPositiveOfCheck83 hp hq h5 h11 ha hc hd hr ht hx hy checked83

end Stage83
#print axioms Stage83.noPositiveOfCheck83
#print axioms Stage83.noPositive83
