import ArithmeticFive105

/-! No scaled center ratios can all belong to an integer interval
of length five if neither endpoint loses multiplicity. -/
namespace Stage105
open Stage95 Stage96 Stage98 Stage99 Stage103 Stage104
set_option maxHeartbeats 1500000

theorem modFiveBand105 {P Q M n r : ℕ} (hp : 1<P) (hq : 1<Q) (hr : 0<r)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → P^i≠Q^j)
    (hh : P ≡ Q [MOD M]) (he : P^2 ≡ 1 [MOD M]) (hm : P^2-1 ∣ 2*M)
    (hl : P^n ∣ Q^r) (hu : Q^r ∣ P^(n+5)) : False := by
  obtain ⟨A,hA⟩ := hl
  obtain ⟨B,hB⟩ := hu
  have hprod : A*B=P^5 := by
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
  have hne' : B≠P := by
    intro h
    rw [h,show n+5=n+4+1 by omega,pow_succ] at hB
    exact hi _ _ (by omega) hr (Nat.eq_of_mul_eq_mul_right (by omega : 0<P) hB)
  have heq : A≠P^2 := by
    intro h
    rw [h,←pow_add] at hA
    exact hi _ _ (by omega) hr hA.symm
  have heq' : B≠P^2 := by
    intro h
    rw [h,show n+5=n+3+2 by omega,pow_add] at hB
    exact hi _ _ (by omega) hr (Nat.eq_of_mul_eq_mul_right (by positivity : 0<P^2) hB)
  have parity (l : ℕ) : P^l ≡ P^(l%2) [MOD M] := by
    conv_lhs => rw [←Nat.div_add_mod l 2,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (he.pow (l/2)).mul_right (P^(l%2))
  have hA' := (shiftQuot103 he hh hA.symm).trans (parity (n+r))
  have he' : Q^2 ≡ 1 [MOD M] := (hh.symm.pow 2).trans he
  have hB' := ((shiftQuot103 he' hh.symm hB.symm).trans (hh.symm.pow _)).trans (parity (r+(n+5)))
  rcases (show (n+r)%2=0 ∨ (n+r)%2=1 by omega) with hv|hv
  · rw [hv,pow_zero] at hA'
    rw [show (r+(n+5))%2=1 by omega,pow_one] at hB'
    exact factorsFive105 hp hm ha hb heq hne' hprod hA' hB'
  rw [hv,pow_one] at hA'
  rw [show (r+(n+5))%2=0 by omega,pow_zero] at hB'
  exact factorsFive105 hp hm hb ha heq' hne ((mul_comm _ _).trans hprod) hB' hA'

theorem centerScaledFive105 {x y k r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x∣y) (h2 : x+2∣y+2)
    (hr : 0<r) (hl : (x+1)^k∣(y+1)^r) (hu : (y+1)^r∣(x+1)^(k+5)) : False := by
  let M := x.lcm (x+2)
  have he : (x+1)^2-1=x*(x+2) := by
    apply Nat.sub_eq_of_eq_add
    ring
  have hh : x ≡ y [MOD M] := by
    rw [Nat.modEq_iff_dvd' hxy.le]
    apply Nat.lcm_dvd (Nat.dvd_sub h0 (dvd_refl _))
    simpa using Nat.dvd_sub h2 (dvd_refl (x+2))
  have hm : (x+1)^2 ≡ 1 [MOD M] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (show 1≤(x+1)^2 by have : 0<(x+1)^2 := (by positivity); omega),he]
    exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hd : (x+1)^2-1 ∣ 2*M := by
    rw [he,←Nat.gcd_mul_lcm]
    exact mul_dvd_mul (show x.gcd (x+2)∣2 by rw [Nat.gcd_self_add_right]; exact Nat.gcd_dvd_right _ _) (dvd_refl _)
  exact modFiveBand105 (by omega) (by omega) hr
    (fun _ _ h h' => rankTwo98 hx hxy hs (by decide : 1≤2) h h')
    (hh.add_right 1) hm hd hl hu

theorem centerFive105 {x y k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x∣y) (h2 : x+2∣y+2)
    (hl : (x+1)^k∣y+1) (hu : y+1∣(x+1)^(k+5)) : False := by
  exact centerScaledFive105 (k:=k) hx hxy hs h0 h2 (by decide : 0<1) (by simpa) (by simpa)
end Stage105
