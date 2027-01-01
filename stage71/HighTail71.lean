import HighPolynomial71
import RootCore71
namespace Stage71
open Stage70 Finset
set_option maxHeartbeats 0

theorem highTailDiff71 (m u n k : Nat) (x : Int) (hk : k≤n) :
    x^k∣highTail71 m u n x-highTail71 m u k x := by
  unfold highTail71
  rw [show n=k+(n-k) by omega,Finset.sum_range_add,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  rw [pow_add x]
  exact ⟨(-1:Int)^(k+j)*(highCoeff71 m u (k+j):Int)*x^j,by ring⟩

theorem highConstMod71 (m u k : Nat) (x : Int) (hm : m=4∨m=8)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : 0<k) :
    x∣highTail71 m u k x-(highScale71:Int) := by
  have H := highTailDiff71 m u k 1 x (by omega)
  simpa [highTail71,highConst71 m u hm hu] using H

theorem squareTrunc4_71 (u k : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤6) :
    (highTail71 4 u k x)^2 ≡ (highFactor71:Int)*halfTail70 u k x [ZMOD x^k] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨R,H⟩ := squareFull4_71 u x hu
  obtain ⟨W,HW⟩ := highTailDiff71 4 u 6 k x hk
  obtain ⟨V,HV⟩ := halfTailDiff70 u 6 k x hk
  have HW' : highTail71 4 u 6 x=highTail71 4 u k x+x^k*W := by linarith only [HW]
  have HV' : halfTail70 u 6 x=halfTail70 u k x+x^k*V := by linarith only [HV]
  have he : x^6=x^k*x^(6-k) := by rw [←pow_add,Nat.add_sub_cancel' hk]
  rw [HW',HV',he] at H
  refine ⟨x^(6-k)*R-2*highTail71 4 u k x*W-x^k*W^2+(highFactor71:Int)*V,?_⟩
  linear_combination H

theorem squareTrunc8_71 (u k : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤6) :
    (highTail71 8 u k x)^2 ≡ (highScale71:Int)*highTail71 4 u k x [ZMOD x^k] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨R,H⟩ := squareFull8_71 u x hu
  obtain ⟨W,HW⟩ := highTailDiff71 8 u 6 k x hk
  obtain ⟨V,HV⟩ := highTailDiff71 4 u 6 k x hk
  have HW' : highTail71 8 u 6 x=highTail71 8 u k x+x^k*W := by linarith only [HW]
  have HV' : highTail71 4 u 6 x=highTail71 4 u k x+x^k*V := by linarith only [HV]
  have he : x^6=x^k*x^(6-k) := by rw [←pow_add,Nat.add_sub_cancel' hk]
  rw [HW',HV',he] at H
  refine ⟨x^(6-k)*R-2*highTail71 8 u k x*W-x^k*W^2+(highScale71:Int)*V,?_⟩
  linear_combination H

theorem highIdentity4_71 (u k : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤6) :
    (1+x)^u*(highTail71 4 u k x)^4 ≡ (highScale71:Int)^4 [ZMOD x^k] := by
  have H := ((squareTrunc4_71 u k x hu hk).pow 2).mul_left ((1+x)^u)
  have Hbase := (Int.modEq_iff_dvd.mpr (halfIdentity70 u k x hu (by omega))).symm
  have Hbase' := Hbase.mul_left ((highFactor71:Int)^2)
  calc
    _ ≡ (1+x)^u*((highFactor71:Int)*halfTail70 u k x)^2 [ZMOD x^k] := by
      simpa only [←pow_mul,show (2:Nat)*2=4 by decide] using H
    _ ≡ (highFactor71:Int)^2*(scale70:Int)^2 [ZMOD x^k] := by
      simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using Hbase'
    _ = (highScale71:Int)^4 := by norm_num [highScale71,highFactor71,scale70]

theorem highIdentity8_71 (u k : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤6) :
    (1+x)^u*(highTail71 8 u k x)^8 ≡ (highScale71:Int)^8 [ZMOD x^k] := by
  have H := ((squareTrunc8_71 u k x hu hk).pow 4).mul_left ((1+x)^u)
  have Hbase := (highIdentity4_71 u k x hu hk).mul_left ((highScale71:Int)^4)
  calc
    _ ≡ (1+x)^u*((highScale71:Int)*highTail71 4 u k x)^4 [ZMOD x^k] := by
      simpa only [←pow_mul,show (2:Nat)*4=8 by decide] using H
    _ ≡ (highScale71:Int)^4*(highScale71:Int)^4 [ZMOD x^k] := by
      simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using Hbase
    _ = (highScale71:Int)^8 := by ring

theorem highPowerCong71 (P U Z : Int) (m u k : Nat) (hm : m=4∨m=8)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤6)
    (h : P^k∣Z^m*(1+P*U)^u-1) :
    P^k∣((highScale71:Int)*Z)^m-(highTail71 m u k (P*U))^m := by
  have H : (1+P*U)^u*(highTail71 m u k (P*U))^m ≡ (highScale71:Int)^m [ZMOD (P*U)^k] := by
    rcases hm with rfl|rfl
    · exact highIdentity4_71 u k (P*U) hu hk
    · exact highIdentity8_71 u k (P*U) hu hk
  obtain ⟨R,HR⟩ := Int.modEq_iff_dvd.mp H.symm
  obtain ⟨V,HV⟩ := h
  rw [mul_pow] at HR
  refine ⟨(highTail71 m u k (P*U))^m*V-Z^m*U^k*R,?_⟩
  rw [mul_pow]
  linear_combination (highTail71 m u k (P*U))^m*HV-Z^m*HR

theorem highBounds71 (p b U m u k : Nat) (hp : 970000000000000<p)
    (hU : 0<U) (hUp : U≤p) (hm : m=4∨m=8) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hk : 0<k) (hk6 : k≤6) (hkb : k≤b) :
    let S := highTail71 m u k (((p^b:Nat):Int)*(U:Int))
    let sign := (-1:Int)^(k-1)
    0 < sign*S ∧ 2*(sign*S)<((p^b:Nat):Int)^k := by
  dsimp only
  let P := p^b
  let C := fun j : Nat => highCoeff71 m u j*U^j
  let f := fun j : Nat => (C j:Int)*(P:Int)^j
  have hPpos : 0<P := by unfold P;positivity
  have hf0 : 0<f 0 := by simp [f,C,highConst71 m u hm hu,highScale71]
  have hcoef (j : Nat) (hj : j<k) : 2*C j<P := by
    have H := (highCoeffBound71 m u j hm hu (by omega)).2
    have H1 : U^j≤p^(b-1) := (Nat.pow_le_pow_left hUp _).trans
      (Nat.pow_le_pow_right (by omega : 0<p) (by omega))
    have H2 : (2*highCoeff71 m u j)*U^j<p*p^(b-1) :=
      Nat.mul_lt_mul_of_lt_of_le (H.trans hp) H1 (by positivity)
    unfold C P
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤b)] at H2
    simpa [mul_assoc] using H2
  have hposC (j : Nat) (hj : j<k) : 0<C j := by
    unfold C
    exact Nat.mul_pos (highCoeffBound71 m u j hm hu (by omega)).1 (pow_pos hU _)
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
  have he : highTail71 m u k ((P:Int)*(U:Int))=altSum70 f k := by
    unfold highTail71 altSum70
    apply Finset.sum_congr rfl
    intro j hj
    unfold f C
    push_cast
    rw [mul_pow]
    ring
  change _ ∧ 2*((-1:Int)^(k-1)*highTail71 m u k ((P:Int)*(U:Int)))<(P:Int)^k
  rw [he]
  refine ⟨H1,?_⟩
  have HH : (2:Int)*(C (k-1):Int)<P := by exact_mod_cast hcoef (k-1) (by omega)
  have hmul := mul_lt_mul_of_pos_right HH (show 0<(P:Int)^(k-1) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left H2 (show (0:Int)≤2 by decide)
  dsimp [f] at hmul2
  rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)] at hmul
  linarith only [hmul,hmul2]


#print axioms Stage71.highIdentity4_71
#print axioms Stage71.highIdentity8_71
#print axioms Stage71.highPowerCong71
#print axioms Stage71.highBounds71
end Stage71
