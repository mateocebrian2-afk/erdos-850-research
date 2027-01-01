import NormalizedCore74
namespace Stage74
open Stage70 Stage71 Stage73 Finset
set_option maxHeartbeats 0

def cut74 (u : Nat) : Nat := if u=3 then 1 else if u≤7 then 2 else 3
def carry74 (u : Nat) : Nat := if u=3∨u=5∨u=7∨u=15 then 6 else 2

theorem cutBound74 (u : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    0<cut74 u ∧ cut74 u≤3 ∧ (carry74 u=2∨carry74 u=6) := by
  rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem normalizedCoeff74 (u : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    halfCoeff70 u 6<(carry74 u-1)*scale70*(cut74 u)^6 := by
  rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- At seven terms only the leading coefficient can exceed P.
    The preceding terms still increase absolutely. -/
theorem halfSeven74 (p U u : Nat) (hp : 970000000000000<p)
    (hU : 0<U) (hUp : U≤p) (hcut : cut74 u*U≤p)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    let S := halfTail70 u 7 (((p^6:Nat):Int)*(U:Int))
    0<S ∧ S<((carry74 u-1:Nat):Int)*scale70*(p:Int)^42 := by
  dsimp only
  let P := p^6
  let C := fun j : Nat => halfCoeff70 u j*U^j
  let f := fun j : Nat => (C j:Int)*(P:Int)^j
  have hf0 : 0<f 0 := by simp [f,C,halfConst70 u hu,scale70]
  have hPpos : 0<P := by unfold P; positivity
  have hcoef (j : Nat) (hj : j<6) : C j<P := by
    have H := standardDigit71 p U u j hp hUp hu hj
    change 2*C j<P at H
    omega
  have hposC (j : Nat) (hj : j<7) : 0<C j := by
    unfold C
    exact Nat.mul_pos (halfCoeffBound70 u j hu (by omega)).1 (pow_pos hU _)
  have hmono : ∀ j<6, f j<f (j+1) := by
    intro j hj
    have hc : (C j:Int)<P := by exact_mod_cast hcoef j hj
    have H := mul_lt_mul_of_pos_right hc (show 0<(P:Int)^j by positivity)
    have H1 : (1:Int)≤C (j+1) := by exact_mod_cast hposC (j+1) (by omega)
    have H2 := mul_le_mul_of_nonneg_right H1 (show (0:Int)≤(P:Int)^(j+1) by positivity)
    dsimp [f]
    rw [pow_succ] at H2 ⊢
    nlinarith only [H,H2]
  obtain ⟨H1,H2⟩ := signedBounds70 f 6 hf0 hmono
  norm_num at H1 H2
  have he : halfTail70 u 7 ((P:Int)*(U:Int))=altSum70 f 7 := by
    unfold halfTail70 altSum70
    apply Finset.sum_congr rfl
    intro j hj
    unfold f C
    push_cast
    rw [mul_pow]
    ring
  change _ ∧ halfTail70 u 7 ((P:Int)*(U:Int))<((carry74 u-1:Nat):Int)*scale70*(p:Int)^42
  rw [he]
  refine ⟨H1,H2.trans_lt ?_⟩
  have Hcoef := normalizedCoeff74 u hu
  have Hcut := Nat.pow_le_pow_left hcut 6
  rw [mul_pow] at Hcut
  have HH := Nat.mul_lt_mul_of_pos_right Hcoef (show 0<U^6 by positivity)
  have HH' : C 6<(carry74 u-1)*scale70*P := by
    unfold C P
    exact HH.trans_le (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ Hcut)
  have HH'' : (C 6:Int)<((carry74 u-1:Nat):Int)*scale70*P := by exact_mod_cast HH'
  have Hlast := mul_lt_mul_of_pos_right HH'' (show 0<(P:Int)^6 by positivity)
  unfold f P at *
  push_cast at Hlast ⊢
  rw [←pow_mul] at Hlast
  norm_num at Hlast
  rw [←pow_mul]
  norm_num
  have Hpow : (p:Int)^42=(p:Int)^6*(p:Int)^36 := by rw [←pow_add]
  rw [Hpow]
  simpa [mul_assoc] using Hlast

theorem halfSevenThree74 (p q a u : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hcarry : carry74 u=6) (hx : 2^a*p^6+1=3*q) :
    (3:Int)∣halfTail70 u 7 (((p^6:Nat):Int)*((2^a:Nat):Int)) := by
  let X := ((p^6:Nat):Int)*((2^a:Nat):Int)
  have H := congrArg (fun n : Nat => (n:ZMod 3)) hx
  push_cast at H
  have Hx : (X:ZMod 3)=-1 := by
    unfold X
    push_cast
    have H3 : (3:ZMod 3)=0 := by decide
    rw [H3,zero_mul] at H
    linear_combination H
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  change (halfTail70 u 7 X:ZMod 3)=0
  unfold halfTail70
  push_cast
  rw [Hx]
  rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [carry74] at hcarry
  all_goals norm_num [halfCoeff70,Finset.sum_range_succ] <;> decide

/-- Strong square-root bound at a common depth, using the normalized
    even (and sometimes 3-divisible) carry. -/
theorem halfNormalizedOne74 (p q a c d t u Z k L : Nat) (eps : Int) (hp : p.Prime)
    (hpmin : 970000000000000<p) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (ha : 5≤a) (hca : c<a) (hZ : 0<Z) (hZodd : Odd Z) (hT : 3^(t-u)=Z^2)
    (heps : eps=1∨eps=-1) (hres : (Z:ZMod p)=(eps:ZMod p))
    (hk : 0<k) (hk10 : k≤10) (hkd : k*6≤d) (hL : L=2∨L=6)
    (hSlo : -(((L-1:Nat):Int)*scale70*(p:Int)^(6*k))<
      halfTail70 u k (((p^6:Nat):Int)*((2^a:Nat):Int)))
    (hShi : halfTail70 u k (((p^6:Nat):Int)*((2^a:Nat):Int))<
      ((L-1:Nat):Int)*scale70*(p:Int)^(6*k))
    (hThree : L=6 → (3:Int)∣(Z:Int))
    (hThreeS : L=6 → (3:Int)∣halfTail70 u k (((p^6:Nat):Int)*((2^a:Nat):Int)))
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^(2*(6*k))<3^(t-u) := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := p^6
  let U := 2^a
  let S := halfTail70 u k ((P:Int)*(U:Int))
  have H := shifted70 p q a 6 c d t u htu hx hy
  rw [hT] at H
  change Z^2*(1+P*U)^u=1+2^c*p^d at H
  have hdiv : ((P:Nat):Int)^k∣(Z:Int)^2*(1+(P:Int)*(U:Int))^u-1 := by
    have H0 : P^k∣2^c*p^d := by
      unfold P
      rw [←pow_mul,Nat.mul_comm 6 k]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hkd) _
    have HH := Int.ofNat_dvd.mpr H0
    push_cast at HH
    have HE := congrArg Int.ofNat H
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at HE
    norm_num at HE
    have H1 : (Z:Int)^2*(1+(P:Int)*(U:Int))^u-1=(2:Int)^c*(p:Int)^d := by linarith only [HE]
    rw [H1]
    exact HH
  have hpow := halfSquaredCong70 (P:Int) (U:Int) (Z:Int) u k hu hk10 hdiv
  have hpow' : (p:Int)^(6*k)∣((scale70:Int)*(Z:Int))^(2^1)-S^(2^1) := by
    simpa [S,P,pow_mul] using hpow
  have hPp : p∣P := by unfold P; exact dvd_pow_self p (by decide)
  have hxp : (p:Int)∣(P:Int)*(U:Int) := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hPp) _
  have hSdiv := hxp.trans (halfConstMod70 u k ((P:Int)*(U:Int)) hu hk)
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hSdiv
  push_cast at hcast
  have hSmod : (S:ZMod p)=(scale70:ZMod p) := sub_eq_zero.mp hcast
  have h2S : ((2*scale70:Nat):Int)∣S-(scale70:Int) := by
    have H : 2∣(2:Nat)^(a-1) := dvd_pow_self _ (by omega)
    have H' := Nat.mul_dvd_mul_left scale70 H
    rw [mul_comm scale70 2] at H'
    exact (Int.natCast_dvd_natCast.mpr H').trans (tailTwo73 p a 6 u k ha hu hk hk10)
  have hcarry2 := twoScaleDiv74 scale70 Z eps S heps hZodd h2S
  have hcarry : ((L*scale70:Nat):Int)∣(scale70:Int)*(Z:Int)-eps*S := by
    rcases hL with rfl|rfl
    · exact hcarry2
    · have h3 : (3:Int)∣(scale70:Int)*(Z:Int)-eps*S :=
        dvd_sub (dvd_mul_of_dvd_right (hThree rfl) _) (dvd_mul_of_dvd_right (hThreeS rfl) _)
      have H := mergeDvd74 (2*scale70) 3 _ (by decide) hcarry2 h3
      convert H using 1 <;> norm_num [scale70]
  have heps2 : eps^2=1 := by rcases heps with rfl|rfl <;> norm_num
  have hno := noCollision73 p q a 6 c d t u Z k eps hp (hp.odd_of_ne_two (by omega)) ha hca htu hu hk hk10 heps2 hT hx hy
  have H1 := normalizedRoot74 p (6*k) scale70 Z L 1 eps S hp (by decide)
    (by omega) (by rcases hL with rfl|rfl <;> norm_num [scale70] <;> omega)
    hZ (by decide) heps hres hSmod hSlo hShi hno hcarry hpow'
  rw [Nat.mul_comm 2 (6*k),pow_mul,hT]
  exact Nat.pow_lt_pow_left H1 (by decide)

#print axioms Stage74.halfSeven74
#print axioms Stage74.halfSevenThree74
#print axioms Stage74.halfNormalizedOne74
end Stage74
