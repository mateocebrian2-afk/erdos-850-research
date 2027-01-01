import Minus103
import RightLoss103
/-! An interval for the center controls both endpoint losses through
the least common multiple of the endpoint gcds. -/
namespace Stage103
open Stage95 Stage96 Stage98 Stage99
set_option maxHeartbeats 1500000

theorem spanBand103 {P Q M n r : ℕ} (hp : 1<P) (hq : 1<Q) (hr : 0<r)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → P^i≠Q^j)
    (hh : P ≡ Q [MOD M]) (he : P^2 ≡ 1 [MOD M])
    (hl : P^n ∣ Q^r) (hu : Q^r ∣ P^(n+2)) : M<P := by
  obtain ⟨A,hA⟩ := hl
  obtain ⟨B,hB⟩ := hu
  have hprod : A*B=P^2 := by
    apply Nat.mul_left_cancel (show 0<P^n by positivity)
    rw [←mul_assoc,←hA,←hB,pow_add]
  have ha : 1<A := by
    have ha0 : 0<A := Nat.pos_of_mul_pos_left (a:=P^n) (by rw [←hA]; positivity)
    by_contra! h
    rw [show A=1 by omega,mul_one] at hA
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [pow_zero] at hA
      exact (Nat.one_lt_pow hr.ne' hq).ne' hA
    exact hi _ _ hn hr hA.symm
  have hb : 1<B := by
    have hb0 : 0<B := Nat.pos_of_mul_pos_left (a:=Q^r) (by rw [←hB]; positivity)
    by_contra! h
    rw [show B=1 by omega,mul_one] at hB
    exact hi _ _ (by omega) hr hB
  have hne : A≠P := by
    intro h
    rw [h,←pow_succ] at hA
    exact hi _ _ (by omega) hr hA.symm
  have ha' := shiftQuot103 he hh hA.symm
  have hb' : B ≡ P^(n+r) [MOD M] := by
    have he' : Q^2 ≡ 1 [MOD M] := (hh.symm.pow 2).trans he
    have h := (shiftQuot103 he' hh.symm hB.symm).trans (hh.symm.pow _)
    rw [show r+(n+2)=n+r+2 by omega,pow_add] at h
    simpa only [mul_one] using h.trans (he.mul_left (P^(n+r)))
  have hp' : P^(n+r) ≡ P^((n+r)%2) [MOD M] := by
    conv_lhs => rw [←Nat.div_add_mod (n+r) 2,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (he.pow ((n+r)/2)).mul_right (P^((n+r)%2))
  have small {Z : ℕ} (hz : 1<Z) (h : Z ≡ P^(n+r) [MOD M]) (hlt : Z<P) : M<P := by
    have hm := h.trans hp'
    rcases (show (n+r)%2=0 ∨ (n+r)%2=1 by omega) with hv|hv
    · rw [hv,pow_zero] at hm
      have := Nat.le_of_dvd (show 0<Z-1 by omega) ((Nat.modEq_iff_dvd' hz.le).mp hm.symm)
      omega
    rw [hv,pow_one] at hm
    have := Nat.le_of_dvd (show 0<P-Z by omega) ((Nat.modEq_iff_dvd' hlt.le).mp hm)
    omega
  rcases lt_or_gt_of_ne hne with h|h
  · exact small ha ha' h
  apply small hb hb'
  by_contra! hle
  have hh' := Nat.mul_lt_mul_of_pos_right h (by omega : 0<B)
  have hle' := Nat.mul_le_mul_left P hle
  rw [pow_two] at hprod
  omega

theorem centerBand103 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : (x+1)^n ∣ (y+1)^r) (hu : (y+1)^r ∣ (x+1)^(n+2)) :
    span99 x y < x+1 := by
  have hh : x ≡ y [MOD span99 x y] := by
    rw [Nat.modEq_iff_dvd' hxy.le]
    apply Nat.lcm_dvd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    simpa using Nat.dvd_sub (Nat.gcd_dvd_right (x+2) (y+2)) (Nat.gcd_dvd_left (x+2) (y+2))
  exact spanBand103 (by omega) (by omega) hr
    (fun _ _ h h' => rankTwo98 hx hxy hs (by decide : 1≤2) h h')
    (hh.add_right 1) (spanRows99 hxy).1 hl hu

theorem endpointsLoss103 {x y : ℕ} (hx : 0<x) (hk : span99 x y < x+1) :
    x+2 ≤ 2*(loss103 x y * loss103 (x+2) (y+2)) := by
  let a := x.gcd y
  let b := (x+2).gcd (y+2)
  have hd : a.gcd b ∣ 2 := by
    have hu : a.gcd b ∣ x := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hv : a.gcd b ∣ x+2 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    exact (Nat.dvd_add_right hu).mp hv
  have hh : a*b ≤ 2*x := by
    rw [←Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul (Nat.le_of_dvd (by decide : 0<2) hd)
      (show span99 x y ≤ x by omega)
  have h0 : loss103 x y * a = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h2 : loss103 (x+2) (y+2) * b = x+2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  apply Nat.le_of_mul_le_mul_left _ hx
  calc
    x*(x+2) = (a*b)*(loss103 x y * loss103 (x+2) (y+2)) := by
      rw [mul_mul_mul_comm,mul_comm a,mul_comm b,h0,h2]
    _ ≤ (2*x)*(loss103 x y * loss103 (x+2) (y+2)) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

theorem simultaneous103 {x y n r s m : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r) (hs' : 0<s)
    (hc : (x+1)^n ∣ (y+1)^r) (hc' : (y+1)^r ∣ (x+1)^(n+2))
    (hf : (x+2)^m ∣ (y+2)^s) (hf' : (y+2)^s ∣ (x+2)^(m+2)) :
    (x+1)*(x+2)^3 < (2*tail95 x y 1)^3 := by
  let M := (x+1).gcd (y+1)
  let t := loss103 (x+1) (y+1)
  have hb : M+2*t≤t^2 := (rightLoss103 hx hxy hs hs' hf).1 hf'
  have ht : t*M=x+1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hp : 0<t := Nat.pos_of_mul_pos_right (b:=M) (by rw [ht]; omega)
  have hh : x+1<t^3 := by
    rw [show t^3=t*t^2 by ring, ←ht]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp
  have he := endpointsLoss103 hx (centerBand103 hx hxy hs hr hc hc')
  calc
    _ < t^3*(x+2)^3 := Nat.mul_lt_mul_of_pos_right hh (by positivity)
    _ ≤ t^3*(2*(loss103 x y * loss103 (x+2) (y+2)))^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 3)
    _ = _ := by simp only [tail95,part95,pow_one,t,loss103]; ring
end Stage103
