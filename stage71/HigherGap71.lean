import HighTail71
import SquareGap70
import Mathlib.FieldTheory.Finite.Basic
namespace Stage71
open Stage70
set_option maxHeartbeats 0

theorem highBoundOne71 (p q a b c d t u Z k m : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hb : 0<b) (hheight : 2^a≤p) (hZ : 0<Z) (hT : 3^(t-u)=Z^m)
    (hm : m=4∨m=8) (hres : (Z:ZMod p)=(-1:ZMod p)^k)
    (hk : 0<k) (hk6 : k≤6) (hkb : k≤b) (hkd : k*b≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^(m*(b*k))<(2*highScale71)^m*3^(t-u) := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := p^b
  let U := 2^a
  let S := highTail71 m u k ((P:Int)*(U:Int))
  have H := shifted70 p q a b c d t u htu hx hy
  rw [hT] at H
  change Z^m*(1+P*U)^u=1+2^c*p^d at H
  have hdiv : ((P:Nat):Int)^k∣(Z:Int)^m*(1+(P:Int)*(U:Int))^u-1 := by
    have H0 : P^k∣2^c*p^d := by
      unfold P
      rw [←pow_mul,Nat.mul_comm b k]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hkd) _
    have HH := Int.ofNat_dvd.mpr H0
    push_cast at HH
    have HE := congrArg Int.ofNat H
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at HE
    norm_num at HE
    have H1 : (Z:Int)^m*(1+(P:Int)*(U:Int))^u-1=(2:Int)^c*(p:Int)^d := by linarith only [HE]
    rw [H1]
    exact HH
  have hpow := highPowerCong71 (P:Int) (U:Int) (Z:Int) m u k hm hu hk6 hdiv
  have hpow' : (p:Int)^(b*k)∣((highScale71:Int)*(Z:Int))^m-S^m := by
    simpa [S,P,pow_mul] using hpow
  obtain ⟨hbs,hbs2⟩ := highBounds71 p b U m u k hpmin (by unfold U; positivity) hheight hm hu hk hk6 hkb
  have hs2 : 2*((-1:Int)^(k-1)*S)<(p:Int)^(b*k) := by simpa [S,P,pow_mul] using hbs2
  have hPp : p∣P := by unfold P; exact dvd_pow_self p hb.ne'
  have hxp : (p:Int)∣(P:Int)*(U:Int) := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hPp) _
  have hSdiv := hxp.trans (highConstMod71 m u k ((P:Int)*(U:Int)) hm hu hk)
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hSdiv
  push_cast at hcast
  have hSmod : (S:ZMod p)=(highScale71:ZMod p) := sub_eq_zero.mp hcast
  have hM : 2*highScale71<p := by unfold highScale71; omega
  have H1 : p^(b*k)<2*highScale71*Z := by
    rcases hm with rfl|rfl
    · exact signedRootBound71 p (b*k) highScale71 Z k 2 S hp (by decide) hM hZ hk (by decide) hres hSmod hbs hs2 hpow'
    · exact signedRootBound71 p (b*k) highScale71 Z k 3 S hp (by decide) hM hZ hk (by decide) hres hSmod hbs hs2 hpow'
  rw [Nat.mul_comm m (b*k),pow_mul,hT,←mul_pow]
  exact Nat.pow_lt_pow_left H1 (by omega)

/-- For a fourth or eighth root with residue ±1, derive the strong gap. -/
theorem highSignGap71 (p q a c d t u Z m : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (hca : c<a)
    (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d)
    (hZ : 0<Z) (hT : 3^(t-u)=Z^m) (hm : m=4∨m=8)
    (hres : (Z:ZMod p)=1 ∨ (Z:ZMod p)=-1)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    m*30<d-6*u+m/2 := by
  have hBound : p^(m*30)<(2*highScale71)^m*3^(t-u) := by
    rcases hres with H|H
    · have hres' : (Z:ZMod p)=(-1:ZMod p)^6 := by norm_num; exact H
      have H1 := highBoundOne71 p q a 6 c d t u Z 6 m hp hpmin htu hu (by decide) hheight hZ hT hm hres'
        (by decide) (by decide) (by decide) (by omega) hx hy
      exact (Nat.pow_le_pow_right hp.pos (by omega : m*30≤m*(6*6))).trans_lt H1
    · have hres' : (Z:ZMod p)=(-1:ZMod p)^5 := by norm_num; exact H
      exact highBoundOne71 p q a 6 c d t u Z 5 m hp hpmin htu hu (by decide) hheight hZ hT hm hres'
        (by decide) (by decide) (by decide) (by omega) hx hy
  have hS : (2*highScale71)^m<p^(m/2) := by
    have H : (2*highScale71)^m≤970000000000000^(m/2) := by rcases hm with rfl|rfl <;> decide
    exact H.trans_lt (Nat.pow_lt_pow_left hpmin (by omega))
  have hUp := shiftUpper70 p q a 6 c d t u hp.pos hca (by have := hu.1; omega) htu (by omega) hx hy
  have H := hBound.trans (Nat.mul_lt_mul_of_lt_of_lt hS hUp)
  rw [←pow_add,Nat.add_comm (m/2)] at H
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp H

theorem rootPowerEq71 (p q a c d t u m : Nat) (hp : p.Prime)
    (huT : u≤t) (hd : 0<d) (hm : 0<m) (hdiv : m∣t-u)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ((3:ZMod p)^((t-u)/m))^m=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have H := shifted70 p q a 6 c d t u huT hx hy
  have HC := congrArg (fun n : Nat => (n:ZMod p)) H
  push_cast at HC
  have hP : (p:ZMod p)^6=0 := by simp
  have hD : (p:ZMod p)^d=0 := by simp [hd.ne']
  rw [hP,hD] at HC
  simp at HC
  rw [←pow_mul,Nat.div_mul_cancel hdiv]
  exact HC

/-- On a small gap the fourth root must be primitive of order 4. -/
theorem fourthPrimitive71 (p q a c d t u : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (hca : c<a)
    (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d)
    (hgap : d-6*u≤118) (hdiv : 4∣t-u)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ((3:ZMod p)^((t-u)/4))^2 = -1 ∧ 4∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let z := (3:ZMod p)^((t-u)/4)
  have hz4 : z^4=1 := rootPowerEq71 p q a c d t u 4 hp htu (by omega) (by decide) hdiv hx hy
  have hz2 : (z^2)^2=1 := by rw [←pow_mul]; exact hz4
  have hroot : z^2=1∨z^2= -1 := by simpa using hz2
  have hn : z^2≠1 := by
    intro H
    have hr : z=1∨z=-1 := by simpa using H
    have hT : 3^(t-u)=(3^((t-u)/4))^4 := by rw [←pow_mul,Nat.div_mul_cancel hdiv]
    have hSigns : ((3^((t-u)/4):Nat):ZMod p)=1∨((3^((t-u)/4):Nat):ZMod p)=-1 := by
      push_cast; exact hr
    have hg := highSignGap71 p q a c d t u (3^((t-u)/4)) 4 hp hpmin hheight hca htu hu hd (by positivity) hT (Or.inl rfl) hSigns hx hy
    omega
  have H2 : z^2=-1 := hroot.resolve_left hn
  have Ho4 : orderOf z∣4 := orderOf_dvd_of_pow_eq_one hz4
  have Ho2 : ¬orderOf z∣2 := fun H => hn (orderOf_dvd_iff_pow_eq_one.mp H)
  have Ho4' : orderOf z∣2^2 := by simpa using Ho4
  obtain ⟨k,hk,heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp Ho4'
  have hk2 : k=2 := by
    by_contra H
    have Hk : k≤1 := by omega
    rw [heq] at Ho2
    exact Ho2 (by simpa using pow_dvd_pow (2:Nat) Hk)
  have Hoe : orderOf z=4 := by simpa [hk2] using heq
  have hzn : z≠0 := by
    intro h; rw [h] at hz4; norm_num at hz4
  have H := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hzn)
  rw [Hoe] at H
  exact ⟨H2,H⟩

/-- The eighth root can never be ±1 anywhere in the stage-68 b=6 cap.
    Its order is therefore 4 or 8, forcing p≡1 (mod 4). -/
theorem eighthOrder71 (p q a c d t u : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (hca : c<a)
    (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d)
    (hcap : d<195+7*u) (hdiv : 8∣t-u)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ((3:ZMod p)^((t-u)/8))^2≠1 ∧ 4∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let z := (3:ZMod p)^((t-u)/8)
  have hz8 : z^8=1 := rootPowerEq71 p q a c d t u 8 hp htu (by omega) (by decide) hdiv hx hy
  have hn : z^2≠1 := by
    intro H
    have hr : z=1∨z=-1 := by simpa using H
    have hT : 3^(t-u)=(3^((t-u)/8))^8 := by rw [←pow_mul,Nat.div_mul_cancel hdiv]
    have hSigns : ((3^((t-u)/8):Nat):ZMod p)=1∨((3^((t-u)/8):Nat):ZMod p)=-1 := by
      push_cast; exact hr
    have hg := highSignGap71 p q a c d t u (3^((t-u)/8)) 8 hp hpmin hheight hca htu hu hd (by positivity) hT (Or.inr rfl) hSigns hx hy
    have hu15 := hu.2.1
    omega
  have Ho8 : orderOf z∣8 := orderOf_dvd_of_pow_eq_one hz8
  have Ho2 : ¬orderOf z∣2 := fun H => hn (orderOf_dvd_iff_pow_eq_one.mp H)
  have Ho8' : orderOf z∣2^3 := by simpa using Ho8
  obtain ⟨k,hk,heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp Ho8'
  have hk2 : 2≤k := by
    by_contra! H
    have Hk : k≤1 := by omega
    rw [heq] at Ho2
    exact Ho2 (by simpa using pow_dvd_pow (2:Nat) Hk)
  have Hoe : 4∣orderOf z := by rw [heq]; exact pow_dvd_pow (2:Nat) hk2
  have hzn : z≠0 := by
    intro h; rw [h] at hz8; norm_num at hz8
  have H := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hzn)
  exact ⟨hn,Hoe.trans H⟩

#print axioms Stage71.highSignGap71
#print axioms Stage71.fourthPrimitive71
#print axioms Stage71.eighthOrder71
end Stage71
