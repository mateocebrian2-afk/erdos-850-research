import RootCore71
import SquareGap70
namespace Stage71
open Stage70 Finset
set_option maxHeartbeats 0
theorem halfBudget71 (p b U u k : Nat) (hp : 970000000000000<p)
    (hU : 0<U) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hk : 0<k) (hk10 : k≤10) (digit : ∀ j<k, 2*(halfCoeff70 u j*U^j)<p^b) :
    let S := halfTail70 u k (((p^b:Nat):Int)*(U:Int))
    let sign := (-1:Int)^(k-1)
    0 < sign*S ∧ 2*(sign*S)<((p^b:Nat):Int)^k := by
  dsimp only
  let P := p^b
  let C := fun j : Nat => halfCoeff70 u j*U^j
  let f := fun j : Nat => (C j:Int)*(P:Int)^j
  have hPpos : 0<P := by unfold P;positivity
  have hf0 : 0<f 0 := by simp [f,C,halfConst70 u hu,scale70]
  have hcoef (j : Nat) (hj : j<k) : 2*C j<P := digit j hj
  have hposC (j : Nat) (hj : j<k) : 0<C j := by
    unfold C
    exact Nat.mul_pos (halfCoeffBound70 u j hu (by omega)).1 (pow_pos hU _)
  have hmono : ∀ j<k-1, f j<f (j+1) := by
    intro j hj
    have hc : (C j:Int)<P := by exact_mod_cast (show C j<P by have H := hcoef j (by omega);omega)
    have H := mul_lt_mul_of_pos_right hc (show 0<(P:Int)^j by positivity)
    have H1 : (1:Int)≤C (j+1) := by exact_mod_cast hposC (j+1) (by omega)
    have H2 := mul_le_mul_of_nonneg_right H1 (show (0:Int)≤(P:Int)^(j+1) by positivity)
    dsimp [f]
    rw [pow_succ] at H2 ⊢
    nlinarith only [H,H2]
  obtain ⟨H1,H2⟩ := signedBounds70 f (k-1) hf0 hmono
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at H1 H2
  have he : halfTail70 u k ((P:Int)*(U:Int))=altSum70 f k := by
    unfold halfTail70 altSum70
    apply Finset.sum_congr rfl
    intro j hj
    unfold f C
    push_cast
    rw [mul_pow]
    ring
  change _ ∧ 2*((-1:Int)^(k-1)*halfTail70 u k ((P:Int)*(U:Int)))<(P:Int)^k
  rw [he]
  refine ⟨H1,?_⟩
  have HH : (2:Int)*(C (k-1):Int)<P := by exact_mod_cast hcoef (k-1) (by omega)
  have hmul := mul_lt_mul_of_pos_right HH (show 0<(P:Int)^(k-1) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left H2 (show (0:Int)≤2 by decide)
  dsimp [f] at hmul2
  rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)] at hmul
  linarith only [hmul,hmul2]


#print axioms Stage71.halfBudget71
end Stage71

namespace Stage71
open Stage70
set_option maxHeartbeats 0

theorem squareBoundOne71 (p q a b c d t u Z k : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hb : 0<b) (hZ : 0<Z) (hT : 3^(t-u)=Z^2)
    (hres : (Z:ZMod p)=(-1:ZMod p)^k) (hk : 0<k) (hk10 : k≤10)
    (hkd : k*b≤d)
    (digit : ∀ j<k, 2*(halfCoeff70 u j*(2^a)^j)<p^b)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^(2*(b*k))<(2*scale70)^2*3^(t-u) := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := p^b
  let U := 2^a
  let S := halfTail70 u k ((P:Int)*(U:Int))
  have H := shifted70 p q a b c d t u htu hx hy
  rw [hT] at H
  change Z^2*(1+P*U)^u=1+2^c*p^d at H
  have hdiv : ((P:Nat):Int)^k∣(Z:Int)^2*(1+(P:Int)*(U:Int))^u-1 := by
    have H0 : P^k∣2^c*p^d := by
      unfold P
      rw [←pow_mul,Nat.mul_comm b k]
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
  have hpow' : (p:Int)^(b*k)∣((scale70:Int)*(Z:Int))^(2^1)-S^(2^1) := by
    simpa [S,P,pow_mul] using hpow
  obtain ⟨hbs,hbs2⟩ := halfBudget71 p b U u k hpmin (by unfold U; positivity) hu hk hk10 digit
  have hs2 : 2*((-1:Int)^(k-1)*S)<(p:Int)^(b*k) := by simpa [S,P,pow_mul] using hbs2
  have hPp : p∣P := by unfold P; exact dvd_pow_self p hb.ne'
  have hxp : (p:Int)∣(P:Int)*(U:Int) := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hPp) _
  have hSdiv := hxp.trans (halfConstMod70 u k ((P:Int)*(U:Int)) hu hk)
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hSdiv
  push_cast at hcast
  have hSmod : (S:ZMod p)=(scale70:ZMod p) := sub_eq_zero.mp hcast
  have H1 := signedRootBound71 p (b*k) scale70 Z k 1 S hp (by decide)
    (show 2*scale70<p by unfold scale70; omega) hZ hk (by decide) hres hSmod hbs hs2 hpow'
  rw [Nat.mul_comm 2 (b*k),pow_mul,hT,←mul_pow]
  exact Nat.pow_lt_pow_left H1 (by decide)

theorem squareBoth71 (p q a b c d t u kE kO : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (hb : 0<b) (hd : 0<d)
    (he : Even kE) (ho : Odd kO) (he0 : 0<kE) (ho0 : 0<kO)
    (he10 : kE≤10) (ho10 : kO≤10) (hed : kE*b≤d) (hod : kO*b≤d)
    (digitE : ∀ j<kE, 2*(halfCoeff70 u j*(2^a)^j)<p^b)
    (digitO : ∀ j<kO, 2*(halfCoeff70 u j*(2^a)^j)<p^b)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^(2*(b*kE))<(2*scale70)^2*3^(t-u) ∨ p^(2*(b*kO))<(2*scale70)^2*3^(t-u) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hEven : Even (t-u) := by
    rcases hTo with ⟨m,hm⟩
    rcases hu.2.2 with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  obtain ⟨r,hr⟩ := hEven
  let Z := 3^r
  have hZ : 0<Z := by unfold Z; positivity
  have hT : 3^(t-u)=Z^2 := by rw [hr,←two_mul,Nat.mul_comm 2 r,pow_mul]
  have H := shifted70 p q a b c d t u htu hx hy
  rw [hT] at H
  have HC := congrArg (fun n : Nat => (n:ZMod p)) H
  push_cast at HC
  have hP : (p:ZMod p)^b=0 := by simp [hb.ne']
  have hD : (p:ZMod p)^d=0 := by simp [hd.ne']
  rw [hP,hD] at HC
  simp at HC
  rcases HC with Hpos|Hneg
  · have hres : (Z:ZMod p)=(-1:ZMod p)^kE := by rw [he.neg_pow,one_pow]; exact Hpos
    exact Or.inl (squareBoundOne71 p q a b c d t u Z kE hp hpmin htu hu hb hZ hT hres he0 he10 hed digitE hx hy)
  · have hres : (Z:ZMod p)=(-1:ZMod p)^kO := by rw [ho.neg_pow,one_pow]; exact Hneg
    exact Or.inr (squareBoundOne71 p q a b c d t u Z kO hp hpmin htu hu hb hZ hT hres ho0 ho10 hod digitO hx hy)

theorem standardDigit71 (p U u j : Nat) (hp : 970000000000000<p) (hU : U≤p)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : j<6) :
    2*(halfCoeff70 u j*U^j)<p^6 := by
  have H := (halfCoeffBound70 u j hu (by omega)).2
  have H1 : U^j≤p^5 := (Nat.pow_le_pow_left hU _).trans (Nat.pow_le_pow_right (by omega : 0<p) (by omega))
  have H2 : (2*halfCoeff70 u j)*U^j<p*p^5 :=
    Nat.mul_lt_mul_of_lt_of_le (H.trans hp) H1 (by positivity)
  rw [←pow_succ'] at H2
  simpa [mul_assoc] using H2

theorem extraDigit71 (p U u j : Nat) (hp : 970000000000000<p) (hU : 32*U≤p)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : j<7) :
    2*(halfCoeff70 u j*U^j)<p^6 := by
  by_cases H : j<6
  · exact standardDigit71 p U u j hp (by omega) hu H
  · have hj6 : j=6 := by omega
    subst j
    have hc : 2*halfCoeff70 u 6<32^6 := by
      rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : U=0
    · simp [h0]; positivity
    have H := Nat.pow_le_pow_left hU 6
    rw [mul_pow] at H
    have H2 := Nat.mul_lt_mul_of_pos_right hc (show 0<U^6 by positivity)
    rw [mul_assoc] at H2
    exact H2.trans_le H

#print axioms Stage71.squareBoth71
#print axioms Stage71.extraDigit71
end Stage71
