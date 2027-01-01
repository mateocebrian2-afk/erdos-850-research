import SquareBoth73
import RefinedFrontier71
namespace Stage73
open Stage70 Stage71
set_option maxHeartbeats 0
theorem refinedGap73 (p q a c d t u : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a) (htu : u<t)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hTo : Odd t) (hd : 6*u+59≤d)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    72+u-1<d-6*u+overhead71 u := by
  have hbd : 6*u≤d := by omega
  have hd42 : 42≤d := by have := hu.1; omega
  have hU : 0<(2:Nat)^a := by positivity
  have hs : (2*scale70)^2<p := by norm_num [scale70]; omega
  have hShift := sharpShift71 p q a 6 c d t u hp.pos hca htu (by have := hu.1; omega) hbd hx hy
  have hUpper := shiftUpper70 p q a 6 c d t u hp.pos hca (by have := hu.1; omega) htu.le hbd hx hy
  by_cases hsmall : 32*2^a≤p
  · have H1 := squareBoth73 p q a 6 c d t u 7 hp hpmin htu.le hu hTo ha hca (by decide) (by omega)
      (by decide) (by decide) (by omega)
      (fun j hj => extraDigit71 p (2^a) u j hpmin hsmall hu hj) hx hy
    change p^84<(2*scale70)^2*3^(t-u) at H1
    have H2 := H1.trans (Nat.mul_lt_mul_of_pos_right hs (by positivity : 0<3^(t-u)))
    rw [show (84:Nat)=83+1 by decide,pow_succ'] at H2
    have H3 := Nat.lt_of_mul_lt_mul_left H2
    have H4 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (H3.trans hUpper)
    rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [overhead71] at * <;> omega
  · have H1 := squareBoth73 p q a 6 c d t u 6 hp hpmin htu.le hu hTo ha hca (by decide) (by omega)
      (by decide) (by decide) (by omega)
      (fun j hj => standardDigit71 p (2^a) u j hpmin hheight hu hj) hx hy
    change p^72<(2*scale70)^2*3^(t-u) at H1
    have Hpow := Nat.pow_lt_pow_left (show p<32*2^a by omega) (show u-1≠0 by have := hu.1; omega)
    rw [mul_pow] at Hpow
    have Hmul := Nat.mul_lt_mul_of_lt_of_lt H1 Hpow
    rw [←pow_add] at Hmul
    have Hmul' : p^(72+(u-1))<((2*scale70)^2*32^(u-1))*((2^a)^(u-1)*3^(t-u)) := by
      simpa [mul_assoc,mul_left_comm,mul_comm] using Hmul
    have HH := Nat.mul_lt_mul_of_lt_of_lt (overheadBound71 p u hpmin hu) hShift
    have Hfinal := Hmul'.trans HH
    rw [←pow_add,Nat.add_comm (overhead71 u)] at Hfinal
    have Hgap := (Nat.pow_lt_pow_iff_right hp.one_lt).mp Hfinal
    omega

def remaining73 : List (Nat×Nat) :=
  remaining71.filter (fun z => decide (72+z.1-1<z.2-6*z.1+overhead71 z.1))

theorem frontier73 (p q a c d t u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a) (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (hprior : (u,d)∈remaining71)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) : (u,d)∈remaining73 := by
  have HH := (List.mem_filter.mp hprior).1
  have H := of_decide_eq_true (List.mem_filter.mp HH).2
  change 6*u+59≤d at H
  exact List.mem_filter.mpr ⟨hprior,decide_eq_true (refinedGap73 p q a c d t u hp hpmin hheight ha hca htu hu hTo H hx hy)⟩

/-- The two targeted charts are impossible directly, without computing
    membership in a finite list or assuming either order multiplier. -/
theorem exclude83or85_73 (p q a c d t : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (ha : 5≤a)
    (hca : c<a) (htu : 3<t) (hTo : Odd t) (hd : d=83∨d=85)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^3) : False := by
  have H := refinedGap73 p q a c d t 3 hp hpmin hheight ha hca htu (by decide) hTo (by omega) hx hy
  rcases hd with rfl|rfl <;> norm_num [overhead71] at H

theorem counts73 : remaining73.length=142 := by native_decide
theorem twoClosed73 : (3,83)∉remaining73 ∧ (3,85)∉remaining73 := by native_decide

#print axioms Stage73.exclude83or85_73
#print axioms Stage73.refinedGap73
#print axioms Stage73.frontier73
#print axioms Stage73.counts73
#print axioms Stage73.twoClosed73
end Stage73
