import RootPoly72
import SquareRoot70
namespace Stage72
open Finset Stage70
set_option maxHeartbeats 0

def factor72 (X Y : Int) : Nat → Int
  | 0 => 0
  | n+1 => X^n+Y*factor72 X Y n

theorem powDiff72 (X Y : Int) (n : Nat) :
    X^n-Y^n=(X-Y)*factor72 X Y n := by
  induction n with
  | zero => simp [factor72]
  | succ n ih =>
    rw [pow_succ,pow_succ,factor72]
    linear_combination Y*ih

theorem factorResidue72 {p : Nat} (X Y : Int) (n : Nat)
    (hXY : (X:ZMod p)=(Y:ZMod p)) :
    (factor72 X Y n:ZMod p)=(n:ZMod p)*(Y:ZMod p)^(n-1) := by
  induction n with
  | zero => simp [factor72]
  | succ n ih =>
    cases n with
    | zero => simp [factor72]
    | succ n =>
      rw [factor72]
      push_cast
      rw [hXY,ih]
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring

/-- Cancel the full m-th power difference in a principal p-adic class. -/
theorem arbitraryCancel72 (p n m : Nat) (X Y : Int) (hp : p.Prime)
    (hm : 0<m) (hmp : m<p) (hXY : (X:ZMod p)=(Y:ZMod p))
    (hY : (Y:ZMod p)≠0) (h : (p:Int)^n∣X^m-Y^m) : (p:Int)^n∣X-Y := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [powDiff72] at h
  have hmne : (m:ZMod p)≠0 := by
    intro H
    exact (not_le_of_gt hmp) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).mp H))
  have hfac : ¬(p:Int)∣factor72 X Y m := by
    intro H
    have H' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr H
    rw [factorResidue72 X Y m hXY] at H'
    exact (mul_ne_zero hmne (pow_ne_zero _ hY)) H'
  exact cancelPrimePower70 p n (X-Y) (factor72 X Y m) hp hfac h

theorem rootConst72 (m u : Nat) : coeff72 m u 0=scale72 m := by
  simp [coeff72,scale72]

theorem rootTailDiff72 (m u n k : Nat) (x : Int) (hk : k≤n) :
    x^k∣rootTail72 m u n x-rootTail72 m u k x := by
  unfold rootTail72
  rw [show n=k+(n-k) by omega,Finset.sum_range_add,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  rw [pow_add x]
  exact ⟨(-1:Int)^(k+j)*(coeff72 m u (k+j):Int)*x^j,by ring⟩

theorem rootConstMod72 (m u : Nat) (x : Int) :
    x∣rootTail72 m u 6 x-(scale72 m:Int) := by
  have H := rootTailDiff72 m u 6 1 x (by decide)
  simpa [rootTail72,rootConst72] using H

theorem rootCong72 (P U Z : Int) (m u : Nat) (hm : 1≤m ∧ m≤27)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (h : P^6∣Z^m*(1+P*U)^u-1) :
    P^6∣((scale72 m:Int)*Z)^m-(rootTail72 m u 6 (P*U))^m := by
  obtain ⟨R,HR⟩ := rootIdentity72 m u (P*U) hm hu
  obtain ⟨V,HV⟩ := h
  rw [mul_pow] at HR
  refine ⟨(rootTail72 m u 6 (P*U))^m*V-Z^m*U^6*R,?_⟩
  rw [mul_pow]
  linear_combination (rootTail72 m u 6 (P*U))^m*HV-Z^m*HR

theorem rootBounds72 (p b U m u k : Nat) (hp : 970000000000000<p)
    (hU : 0<U) (hUp : U≤p) (hm : 1≤m ∧ m≤27) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hk : 0<k) (hk6 : k≤6) (hkb : k≤b) :
    let S := rootTail72 m u k (((p^b:Nat):Int)*(U:Int))
    let sign := (-1:Int)^(k-1)
    0 < sign*S ∧ 2*(sign*S)<((p^b:Nat):Int)^k := by
  dsimp only
  let P := p^b
  let C := fun j : Nat => coeff72 m u j*U^j
  let f := fun j : Nat => (C j:Int)*(P:Int)^j
  have hPpos : 0<P := by unfold P;positivity
  have hf0 : 0<f 0 := by
    have hmpos : 0<m := by omega
    simp [f,C,rootConst72,scale72]
    positivity
  have hcoef (j : Nat) (hj : j<k) : 2*C j<P := by
    have H := (coeffBound72 m u j hm hu (by omega)).2
    have H1 : U^j≤p^(b-1) := (Nat.pow_le_pow_left hUp _).trans
      (Nat.pow_le_pow_right (by omega : 0<p) (by omega))
    have H2 : (2*coeff72 m u j)*U^j<p*p^(b-1) :=
      Nat.mul_lt_mul_of_lt_of_le (H.trans hp) H1 (by positivity)
    unfold C P
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤b)] at H2
    simpa [mul_assoc] using H2
  have hposC (j : Nat) (hj : j<k) : 0<C j := by
    unfold C
    exact Nat.mul_pos (coeffBound72 m u j hm hu (by omega)).1 (pow_pos hU _)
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
  have he : rootTail72 m u k ((P:Int)*(U:Int))=altSum70 f k := by
    unfold rootTail72 altSum70
    apply Finset.sum_congr rfl
    intro j hj
    unfold f C
    push_cast
    rw [mul_pow]
    ring
  change _ ∧ 2*((-1:Int)^(k-1)*rootTail72 m u k ((P:Int)*(U:Int)))<(P:Int)^k
  rw [he]
  refine ⟨H1,?_⟩
  have HH : (2:Int)*(C (k-1):Int)<P := by exact_mod_cast hcoef (k-1) (by omega)
  have hmul := mul_lt_mul_of_pos_right HH (show 0<(P:Int)^(k-1) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left H2 (show (0:Int)≤2 by decide)
  dsimp [f] at hmul2
  rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)] at hmul
  linarith only [hmul,hmul2]

/-- For a principal residue root Z≡1 mod p, depth six is negative.
    Arbitrary m below p is allowed, not just powers of two. -/
theorem principalLower72 (p U Z m u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hU : 0<U) (hUp : U≤p) (hZ : 0<Z) (hres : (Z:ZMod p)=1)
    (hm : 1≤m ∧ m≤27) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (h : ((p^6:Nat):Int)^6∣(Z:Int)^m*(1+((p^6:Nat):Int)*(U:Int))^u-1) :
    p^36<2*(scale72 m)*Z := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := p^6
  let M := (scale72 m:Int)
  let S := rootTail72 m u 6 ((P:Int)*(U:Int))
  have hM := scaleBounds72 m hm
  obtain ⟨hbs,hbs2⟩ := rootBounds72 p 6 U m u 6 hpmin hU hUp hm hu (by decide) (by decide) le_rfl
  change 0<(-1:Int)^(6-1)*S at hbs
  change 2*((-1:Int)^(6-1)*S)<(P:Int)^6 at hbs2
  norm_num at hbs hbs2
  have hneg : S<0 := by linarith only [hbs]
  have hpow := rootCong72 (P:Int) (U:Int) (Z:Int) m u hm hu h
  have hpow' : (p:Int)^36∣(M*(Z:Int))^m-S^m := by simpa [M,S,P,←pow_mul] using hpow
  have hPp : p∣P := by unfold P; exact dvd_pow_self p (by decide)
  have hxp : (p:Int)∣(P:Int)*(U:Int) := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hPp) _
  have hSD := hxp.trans (rootConstMod72 m u ((P:Int)*(U:Int)))
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hSD
  push_cast at hcast
  have hSmod : (S:ZMod p)=(scale72 m:ZMod p) := sub_eq_zero.mp hcast
  have hMne : (scale72 m:ZMod p)≠0 := by
    intro H
    have H' := Nat.le_of_dvd hM.1 ((ZMod.natCast_eq_zero_iff _ _).mp H)
    omega
  have hXS : ((M*(Z:Int):Int):ZMod p)=(S:ZMod p) := by
    unfold M; push_cast; rw [hres,hSmod,mul_one]
  have hSnon : (S:ZMod p)≠0 := by rw [hSmod]; exact hMne
  have H := arbitraryCancel72 p 36 m (M*(Z:Int)) S hp (by omega) (by omega) hXS hSnon hpow'
  have Hpos : 0<M*(Z:Int)-S := by
    have H := mul_pos (show 0<M by unfold M; exact_mod_cast hM.1) (show (0:Int)<Z by exact_mod_cast hZ)
    linarith only [H,hneg]
  have Hle := Int.le_of_dvd Hpos H
  have Hbound : 2*(-S)<(p:Int)^36 := by simpa [P,←pow_mul] using hbs2
  exact_mod_cast (show (p:Int)^36<2*(scale72 m:Int)*(Z:Int) by unfold M at Hle; linarith only [Hle,Hbound])

#print axioms Stage72.arbitraryCancel72
#print axioms Stage72.principalLower72
end Stage72
