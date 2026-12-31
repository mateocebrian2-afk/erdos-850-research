import NegativeTail67
import LowHeightRemainder66
namespace Stage67
open Stage66
set_option maxHeartbeats 0

/-- All the inverse-binomial coefficients fit at depths k<=b<=...
    provided k<=30, 2^a<=p and u=3,5,7. -/
theorem negBounds67 (p b U u k : Nat) (hp : 970000000000000<p)
    (hU : 0<U) (hUp : U≤p) (hu : u=3∨u=5∨u=7)
    (hk : 0<k) (hke : Even k) (hk30 : k≤30) (hkb : k≤b) :
    let S := negTail67 u k (((p^b:Nat):Int)*(U:Int))
    0 < -S ∧ 2*(-S)<((p^b:Nat):Int)^k := by
  dsimp only
  let P := p^b
  let C := fun j : Nat => Nat.choose (u+j-1) j*U^j
  let f := fun j : Nat => (C j:Int)*(P:Int)^j
  have hPpos : 0<P := by unfold P;positivity
  have hu1 : 1≤u := by rcases hu with h|h|h <;> omega
  have hf0 : 0<f 0 := by simp [f,C]
  have hcoef (j : Nat) (hj : j<k) : 2*C j<P := by
    have H := coefBound67 u j hu (by omega)
    have H1 : U^j≤p^(b-1) := (Nat.pow_le_pow_left hUp _).trans
      (Nat.pow_le_pow_right (by omega : 0<p) (by omega))
    have H2 : (2*Nat.choose (u+j-1) j)*U^j<p*p^(b-1) :=
      Nat.mul_lt_mul_of_lt_of_le (H.trans hp) H1 (by positivity)
    unfold C P
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤b)] at H2
    simpa [mul_assoc] using H2
  have hposC (j : Nat) : 0<C j := by
    unfold C
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos hU _)
  have hmono : ∀ j<k-1, f j<f (j+1) := by
    intro j hj
    have hc : (C j:Int)<P := by exact_mod_cast (show C j<P by have H := hcoef j (by omega);omega)
    have H := mul_lt_mul_of_pos_right hc (show 0<(P:Int)^j by positivity)
    have H1 : (1:Int)≤C (j+1) := by exact_mod_cast hposC (j+1)
    have H2 := mul_le_mul_of_nonneg_right H1 (show (0:Int)≤(P:Int)^(j+1) by positivity)
    dsimp [f]
    rw [pow_succ] at H2 ⊢
    nlinarith only [H,H2]
  obtain ⟨H1,H2⟩ := signedBounds66 f (k-1) hf0 hmono
  have hodd : Odd (k-1) := by rcases hke with ⟨r,hr⟩; exact ⟨r-1,by omega⟩
  have hsign : (-1:Int)^(k-1) = -1 := by
    obtain ⟨r,hr⟩ := hodd
    rw [hr,pow_add,pow_mul]
    norm_num
  rw [hsign,neg_one_mul,Nat.sub_add_cancel (by omega : 1≤k)] at H1 H2
  have he : negTail67 u k ((P:Int)*(U:Int))=altSum66 f k := by
    unfold negTail67 altSum66
    apply Finset.sum_congr rfl
    intro j hj
    unfold f C
    push_cast
    rw [mul_pow]
    ring
  change _ ∧ 2*(-negTail67 u k ((P:Int)*(U:Int)))<(P:Int)^k
  rw [he]
  refine ⟨H1,?_⟩
  have HH : (2:Int)*(C (k-1):Int)<P := by exact_mod_cast hcoef (k-1) (by omega)
  have hmul := mul_lt_mul_of_pos_right HH (show 0<(P:Int)^(k-1) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left H2 (show (0:Int)≤2 by decide)
  dsimp [f] at hmul2
  rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)] at hmul
  linarith only [hmul,hmul2]

theorem shifted67 (p q a b c d t u : Nat) (htu : u≤t)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    3^(t-u)*(1+p^b*2^a)^u=1+2^c*p^d := by
  rw [show 1+p^b*2^a=2^a*p^b+1 by ring,hx,mul_pow,←mul_assoc,←pow_add,
    Nat.sub_add_cancel htu,←hy,add_comm]

theorem pTailLower67 (p q a b c d t u k : Nat)
    (hp : 970000000000000<p) (hheight : 2^a≤p) (htu : u≤t)
    (hu : u=3∨u=5∨u=7) (hk : 0<k) (hke : Even k) (hk30 : k≤30) (hkb : k≤b)
    (hkd : k*b≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (p^b)^k<2*3^(t-u) := by
  let P := p^b
  let U := 2^a
  let C := 3^(t-u)
  have H := shifted67 p q a b c d t u htu hx hy
  change C*(1+P*U)^u=1+2^c*p^d at H
  have hdiv : ((P:Nat):Int)^k∣(C:Int)*(1+(P:Int)*(U:Int))^u-1 := by
    have H0 : P^k∣2^c*p^d := by
      unfold P
      rw [←pow_mul,Nat.mul_comm b k]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hkd) _
    have HH := Int.ofNat_dvd.mpr H0
    push_cast at HH
    have HE := congrArg Int.ofNat H
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at HE
    norm_num at HE
    have H1 : (C:Int)*(1+(P:Int)*(U:Int))^u-1=(2:Int)^c*(p:Int)^d := by linarith only [HE]
    rw [H1]
    exact HH
  have hD := recoverNegative67 (P:Int) (U:Int) (C:Int) u k hu hk30 hdiv
  obtain ⟨hS,hSb⟩ := negBounds67 p b U u k hp (by unfold U; positivity) hheight hu hk hke hk30 hkb
  have hC : (0:Int)<C := by unfold C; positivity
  have Hle := Int.le_of_dvd (show 0<(C:Int)-negTail67 u k ((P:Int)*(U:Int)) by linarith only [hC,hS]) hD
  exact_mod_cast (show (P:Int)^k<2*(C:Int) by linarith only [Hle,hSb])

/-- The actual shifted equation imposes the independent strict upper
    bound C<p^(d-bu) whenever c<a. -/
theorem shiftUpper67 (p q a b c d t u : Nat) (hp : 0<p) (hca : c<a)
    (hu : 0<u) (htu : u≤t) (hbd : b*u≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    3^(t-u)<p^(d-b*u) := by
  by_contra! h
  have H := shifted67 p q a b c d t u htu hx hy
  have hX : (p^b*2^a)^u<(1+p^b*2^a)^u := Nat.pow_lt_pow_left (by omega) hu.ne'
  have H1 : p^(d-b*u)*(p^b*2^a)^u<3^(t-u)*(1+p^b*2^a)^u := by
    exact Nat.mul_lt_mul_of_le_of_lt h hX (by positivity)
  rw [H,mul_pow,←pow_mul p b u,←mul_assoc,←pow_add,Nat.sub_add_cancel hbd,←pow_mul 2 a u,mul_comm (p^d)] at H1
  have hca' : c+1≤a*u := by
    have HH := Nat.le_mul_of_pos_right a hu
    omega
  have h2 : 2^(c+1)≤2^(a*u) := Nat.pow_le_pow_right (by decide) hca'
  have h2' := Nat.mul_le_mul_right (p^d) h2
  rw [pow_succ] at h2'
  have hpos : 0<2^c*p^d := by positivity
  nlinarith only [H1,h2',hpos]

theorem pTailExcl67 (p q a b c d t u k : Nat)
    (hp : 970000000000000<p) (hheight : 2^a≤p) (hca : c<a)
    (htu : u≤t) (hu : u=3∨u=5∨u=7)
    (hk : 0<k) (hke : Even k) (hk30 : k≤30) (hkb : k≤b)
    (hkd : k*b≤d) (hbd : b*u≤d) (hgap : d-b*u<k*b)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) : False := by
  have H := pTailLower67 p q a b c d t u k hp hheight htu hu hk hke hk30 hkb hkd hx hy
  have H' := shiftUpper67 p q a b c d t u (by omega) hca (by rcases hu with h|h|h <;> omega) htu hbd hx hy
  have H1 := Nat.mul_lt_mul_of_pos_left H' (by decide : 0<(2:Nat))
  have H2 : 2*p^(d-b*u)≤p^(d-b*u+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  have H3 : p^(d-b*u+1)≤p^(k*b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [←pow_mul,Nat.mul_comm b k] at H
  exact (not_lt_of_ge ((H1.trans_le H2).trans_le H3).le) H

#print axioms Stage67.negBounds67
#print axioms Stage67.pTailLower67
#print axioms Stage67.shiftUpper67
#print axioms Stage67.pTailExcl67
end Stage67
