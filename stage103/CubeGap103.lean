import Remainder103
import CubeFactors103
import SquareFactors103

/-! A constraint relating the center denominator to an interval
of possible multiplicity ratios at the right endpoint. -/
namespace Stage103
open Stage98
set_option maxHeartbeats 1500000

private theorem factor103 {P Q M n r A : ℕ} (_hm : 0<M) (_hp : 1<P)
    (hx : P ≡ 1 [MOD M]) (hy : Q ≡ 1 [MOD M]) (hr : 0<r)
    (hi : ∀ i j : ℕ, 0 < i → 0<j → P^i≠Q^j)
    (ha : P^n*A=Q^r) (hq : 1<Q) :
    ∃ j : ℕ, 0<j ∧ A=j*M+1 ∧ A≠P := by
  have ha0 : 0<A := Nat.pos_of_mul_pos_left (a:=P^n) (by rw [ha]; positivity)
  have he : A≠1 := by
    rintro rfl
    rw [mul_one] at ha
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact (Nat.one_lt_pow hr.ne' hq).ne ha
    exact hi _ _ hn hr ha
  have hh : A ≡ 1 [MOD M] := by
    have hh := ((hx.pow n).mul_right A).symm.trans (by rw [ha]; exact hy.pow r : P^n*A ≡ 1^r [MOD M])
    simpa only [one_pow,one_mul] using hh
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' ha0).mp hh.symm
  have hj' : A=j*M+1 := by rw [mul_comm M j] at hj; omega
  refine ⟨j,?_,hj',?_⟩
  · by_contra! h
    rw [show j=0 by omega,zero_mul] at hj'
    omega
  intro ht
  rw [ht,←pow_succ] at ha
  exact hi _ _ (by omega) hr ha

private theorem split103 {P Q M n r t w : ℕ} (hm : 0<M) (hp : 1<P) (hq : 1<Q)
    (hx : P=t*M+1) (hy : Q ≡ 1 [MOD M]) (hr : 0<r) (hw : 2≤w)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → P^i≠Q^j)
    (hl : P^n ∣ Q^r) (hu : Q^r ∣ P^(n+w)) :
    ∃ j k : ℕ, 0<j ∧ 0<k ∧ j≠t ∧ k≠t ∧ (j*M+1)*(k*M+1)=(t*M+1)^w := by
  have hx' : P ≡ 1 [MOD M] := by
    rw [hx]
    simpa only [zero_add] using (dvd_mul_left M t).modEq_zero_nat.add_right 1
  obtain ⟨A,hA⟩ := hl
  obtain ⟨B,hB⟩ := hu
  have hprod : A*B=P^w := by
    apply Nat.mul_left_cancel (show 0<P^n by positivity)
    rw [←mul_assoc,←hA,←hB,pow_add]
  obtain ⟨j,hj,hje,hjp⟩ := factor103 hm hp hx' hy hr hi hA.symm hq
  have hb : 0<B := Nat.pos_of_mul_pos_left (a:=Q^r) (by rw [←hB]; positivity)
  have hne : B≠1 := by
    rintro rfl
    rw [mul_one] at hB
    exact hi _ _ (by omega) hr hB
  have hbp : B≠P := by
    intro h
    rw [h, show n+w=(n+w-1)+1 by omega, pow_succ] at hB
    exact hi _ _ (by omega) hr (Nat.eq_of_mul_eq_mul_right (by omega : 0<P) hB)
  have hm' : B ≡ 1 [MOD M] := by
    have hh := ((hy.pow r).mul_right B).symm.trans
      (by rw [←hB]; exact hx'.pow (n+w) : Q^r*B ≡ 1^(n+w) [MOD M])
    simpa only [one_pow,one_mul] using hh
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hb).mp hm'.symm
  have hke : B=k*M+1 := by rw [mul_comm M k] at hk; omega
  have hk' : 0<k := by
    by_contra! h
    rw [show k=0 by omega,zero_mul] at hke
    omega
  rw [hje,hke,hx] at hprod
  exact ⟨j,k,hj,hk',by rintro rfl; omega,by rintro rfl; omega,hprod⟩

theorem cubeGap103 {P Q M n r t : ℕ} (hm : 0<M) (ht : 0<t) (hp : 1<P) (hq : 1<Q)
    (hx : P=t*M+1) (hy : Q ≡ 1 [MOD M]) (hr : 0<r)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → P^i≠Q^j)
    (hl : P^n ∣ Q^r) (hu : Q^r ∣ P^(n+3)) : 1<t ∧ M<4*t^6 := by
  obtain ⟨j,k,hj,hk,h1,h2,he⟩ := split103 hm hp hq hx hy hr (by decide : 2≤3) hi hl hu
  rcases le_total j k with h|h
  · exact cubeRemainder103 ht hj (cubeFactors103 hm ht hj h he) h1
      (by rw [←he]; exact dvd_mul_right _ _)
  rw [mul_comm (j*M+1)] at he
  exact cubeRemainder103 ht hk (cubeFactors103 hm ht hk h he) h2
    (by rw [←he]; exact dvd_mul_right _ _)

theorem squareGap103 {P Q M n r t : ℕ} (hm : 0<M) (ht : 0<t) (hp : 1<P) (hq : 1<Q)
    (hx : P=t*M+1) (hy : Q ≡ 1 [MOD M]) (hr : 0<r)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → P^i≠Q^j)
    (hl : P^n ∣ Q^r) (hu : Q^r ∣ P^(n+2)) : M+2*t≤t^2 := by
  obtain ⟨j,k,hj,hk,h1,_,he⟩ := split103 hm hp hq hx hy hr (by decide : 2≤2) hi hl hu
  exact squareFactors103 hm ht hj hk h1 he
end Stage103
