import SquareBudget71
import Frontier70
namespace Stage71
open Stage70
set_option maxHeartbeats 0

def overhead71 (u : Nat) : Nat := if u=3 then 1 else if u≤13 then 2 else 3

theorem overheadBound71 (p u : Nat) (hp : 970000000000000<p)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) : (2*scale70)^2*32^(u-1)<p^(overhead71 u) := by
  have H : (2*scale70)^2*32^(u-1)≤970000000000000^(overhead71 u) := by
    rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact H.trans_lt (Nat.pow_lt_pow_left hp (by unfold overhead71; split_ifs <;> decide))

/-- Keep the factor U^(u-1) instead of dropping it in the shift bound. -/
theorem sharpShift71 (p q a b c d t u : Nat) (hp : 0<p)
    (hca : c<a) (htu : u<t) (hu : 0<u) (hbd : b*u≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (2^a)^(u-1)*3^(t-u)<p^(d-b*u) := by
  have H := shifted70 p q a b c d t u (by omega) hx hy
  let X := p^b*2^a
  let C := 3^(t-u)
  change C*(1+X)^u=1+2^c*p^d at H
  have h1 : X^u+1≤(1+X)^u := Nat.pow_lt_pow_left (by omega) hu.ne'
  have hpos : 1<C := by unfold C; exact Nat.one_lt_pow (by omega) (by decide)
  have H1 := Nat.mul_le_mul_left C h1
  rw [Nat.mul_add,Nat.mul_one,H] at H1
  have H2 : C*X^u<2^c*p^d := by omega
  have htw : (2:Nat)^c≤2^a := Nat.pow_le_pow_right (by decide) hca.le
  have hpow : 2^c*(2^a)^(u-1)≤(2^a)^u := by
    have H := Nat.mul_le_mul_right ((2^a)^(u-1)) htw
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤u)] at H
    exact H
  have H3 := Nat.mul_le_mul_left (C*(p^b)^u) hpow
  unfold X at H2
  rw [mul_pow,←mul_assoc] at H2
  have H4 := H3.trans_lt H2
  rw [←pow_mul] at H4
  have H5 : 2^c*(p^(b*u)*((2^a)^(u-1)*C))<2^c*p^d := by
    simpa [mul_assoc,mul_left_comm,mul_comm] using H4
  have H6 := Nat.lt_of_mul_lt_mul_left H5
  have he : p^d=p^(b*u)*p^(d-b*u) := by rw [←pow_add,Nat.add_comm,Nat.sub_add_cancel hbd]
  rw [he] at H6
  exact Nat.lt_of_mul_lt_mul_left H6

theorem refinedGap71 (p q a c d t u : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (hca : c<a) (htu : u<t)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hTo : Odd t) (hd : 6*u+59≤d)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    60+u-1<d-6*u+overhead71 u := by
  have hbd : 6*u≤d := by omega
  have hd42 : 42≤d := by have := hu.1; omega
  have hU : 0<(2:Nat)^a := by positivity
  have hs : (2*scale70)^2<p := by norm_num [scale70]; omega
  have hShift := sharpShift71 p q a 6 c d t u hp.pos hca htu (by have := hu.1; omega) hbd hx hy
  have hUpper := shiftUpper70 p q a 6 c d t u hp.pos hca (by have := hu.1; omega) htu.le hbd hx hy
  by_cases hsmall : 32*2^a≤p
  · have H := squareBoth71 p q a 6 c d t u 6 7 hp hpmin htu.le hu hTo (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (fun j hj => extraDigit71 p (2^a) u j hpmin hsmall hu (by omega))
      (fun j hj => extraDigit71 p (2^a) u j hpmin hsmall hu hj) hx hy
    have H1 : p^72<(2*scale70)^2*3^(t-u) := by
      rcases H with H|H
      · exact H
      · exact (Nat.pow_le_pow_right hp.pos (by decide : 72≤84)).trans_lt H
    have H2 := H1.trans (Nat.mul_lt_mul_of_pos_right hs (by positivity : 0<3^(t-u)))
    rw [show (72:Nat)=71+1 by decide,pow_succ'] at H2
    have H3 := Nat.lt_of_mul_lt_mul_left H2
    have H4 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (H3.trans hUpper)
    rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [overhead71] at * <;> omega
  · have H := squareBoth71 p q a 6 c d t u 6 5 hp hpmin htu.le hu hTo (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (fun j hj => standardDigit71 p (2^a) u j hpmin hheight hu hj)
      (fun j hj => standardDigit71 p (2^a) u j hpmin hheight hu (by omega)) hx hy
    have H1 : p^60<(2*scale70)^2*3^(t-u) := by
      rcases H with H|H
      · exact (Nat.pow_le_pow_right hp.pos (by decide : 60≤72)).trans_lt H
      · exact H
    have Hpow := Nat.pow_lt_pow_left (show p<32*2^a by omega) (show u-1≠0 by have := hu.1; omega)
    rw [mul_pow] at Hpow
    have Hmul := Nat.mul_lt_mul_of_lt_of_lt H1 Hpow
    rw [←pow_add] at Hmul
    have Hmul' : p^(60+(u-1))<((2*scale70)^2*32^(u-1))*((2^a)^(u-1)*3^(t-u)) := by
      simpa [mul_assoc,mul_left_comm,mul_comm] using Hmul
    have HH := Nat.mul_lt_mul_of_lt_of_lt (overheadBound71 p u hpmin hu) hShift
    have Hfinal := Hmul'.trans HH
    rw [←pow_add,Nat.add_comm (overhead71 u)] at Hfinal
    have Hgap := (Nat.pow_lt_pow_iff_right hp.one_lt).mp Hfinal
    omega

def remaining71 : List (Nat×Nat) :=
  remaining70.filter (fun z => decide (60+z.1-1<z.2-6*z.1+overhead71 z.1))

theorem frontier71 (p q a c d t u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (hca : c<a) (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (hprior : (u,d)∈remaining70)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) : (u,d)∈remaining71 := by
  have H := of_decide_eq_true (List.mem_filter.mp hprior).2
  change 6*u+59≤d at H
  exact List.mem_filter.mpr ⟨hprior,decide_eq_true (refinedGap71 p q a c d t u hp hpmin hheight hca htu hu hTo H hx hy)⟩

theorem counts71 : remaining71.length=168 := by native_decide
theorem smallCounts71 : (remaining71.filter (fun z => decide (z.2-6*z.1≤118))).length=107 := by native_decide
#print axioms Stage71.refinedGap71
#print axioms Stage71.frontier71
#print axioms Stage71.counts71
#print axioms Stage71.smallCounts71
end Stage71
