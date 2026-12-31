import Spacing63
namespace Stage64
open Stage63
set_option maxHeartbeats 0

/-- Eliminate the common factor 3^h at any modulus. -/
theorem cross64 (N C X Y k1 k2 u1 u2 : Nat) (hc : N.Coprime C)
    (h1 : C^k1*X^u1 ≡ 1 [MOD N]) (h2 : C^k2*Y^u2 ≡ 1 [MOD N]) :
    X^(u1*k2) ≡ Y^(u2*k1) [MOD N] := by
  have H1 := h1.pow k2
  have H2 := h2.pow k1
  rw [mul_pow,←pow_mul,←pow_mul,one_pow] at H1 H2
  rw [Nat.mul_comm k2 k1] at H2
  exact (H1.trans H2.symm).cancel_left_of_coprime (hc.pow_right _)

theorem crossFirst64 (P U R A B : Nat) (hp : 0<P) (hcop : P.Coprime U)
    (hm : (1+P*U)^A ≡ (1+P*(R*U))^B [MOD P^3]) :
    A ≡ B*R [MOD P] := by
  have h := hm.of_dvd (pow_dvd_pow P (by decide : 2≤3))
  have H := (firstDigit63 P U A).symm.trans (h.trans (firstDigit63 P (R*U) B))
  have H1 := Nat.ModEq.add_left_cancel' 1 H
  rw [pow_two] at H1
  have H2 := Nat.ModEq.mul_left_cancel' hp.ne' H1
  rw [←mul_assoc] at H2
  exact H2.cancel_right_of_coprime hcop

/-- Second digit of the cross identity adds one full modulus S whenever
    S divides P and R=1 mod S. No assumption of exact valuation is used. -/
theorem crossLift64 (P S U R A B : Nat)
    (hp : 0<P) (hA : 0<A) (hB : 0<B)
    (hS : S∣P) (hR : R ≡ 1 [MOD S])
    (hU : P.Coprime U) (h2U : (P*S).Coprime (2*U))
    (hm : (1+P*U)^A ≡ (1+P*(R*U))^B [MOD P^3]) :
    A ≡ B*R [MOD P*S] := by
  have hAB := crossFirst64 P U R A B hp hU hm
  have hABs : A ≡ B [MOD S] := (hAB.of_dvd hS).trans (by simpa using hR.mul_left B)
  have hpred : A-1 ≡ B-1 [MOD S] := by
    have H : A-1+1 ≡ B-1+1 [MOD S] := by
      simpa only [Nat.sub_add_cancel (by omega : 1≤A),Nat.sub_add_cancel (by omega : 1≤B)] using hABs
    exact Nat.ModEq.add_right_cancel' 1 H
  have hRU : R*U ≡ U [MOD S] := by simpa using hR.mul_right U
  have hquad : A*(A-1)*U^2 ≡ B*(B-1)*(R*U)^2 [MOD S] :=
    (hABs.mul hpred).mul ((hRU.symm).pow 2)
  have H := (secondDigit63 P U A).symm.trans ((hm.mul_left 2).trans (secondDigit63 P (R*U) B))
  have hdiv : P^2*S∣P^3 := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ hS
  have H0 := H.of_dvd hdiv
  have he1 : 2+2*A*P*U+A*(A-1)*P^2*U^2=2+P*(2*A*U+P*(A*(A-1)*U^2)) := by ring
  have he2 : 2+2*B*P*(R*U)+B*(B-1)*P^2*(R*U)^2=2+P*(2*B*(R*U)+P*(B*(B-1)*(R*U)^2)) := by ring
  rw [he1,he2,show P^2*S=P*(P*S) by ring] at H0
  have H1 := Nat.ModEq.mul_left_cancel' hp.ne' (Nat.ModEq.add_left_cancel' 2 H0)
  have hQ := hquad.mul_left' P
  have H2 := hQ.add_right_cancel H1
  have he3 : 2*A*U=A*(2*U) := by ring
  have he4 : 2*B*(R*U)=(B*R)*(2*U) := by ring
  rw [he3,he4] at H2
  exact H2.cancel_right_of_coprime h2U

/-- In the low branch R is not 1 mod P. A congruence at the larger
    modulus P*S implies strict spacing after ruling out exact equality. -/
theorem lowGap64 (P S U R A B L : Nat)
    (hp : 0<P) (hA : 0<A) (hB : 0<B) (hRpos : 0<R)
    (hS : S∣P) (hR : R ≡ 1 [MOD S]) (hnR : ¬R ≡ 1 [MOD P])
    (hU : P.Coprime U) (h2U : (P*S).Coprime (2*U))
    (hBRU : P.Coprime (B*R*U^2))
    (hAL : A<L) (hBL : B<L)
    (hm : (1+P*U)^A ≡ (1+P*(R*U))^B [MOD P^3]) :
    P*S<L*R := by
  by_contra! hbig
  have H := crossLift64 P S U R A B hp hA hB hS hR hU h2U hm
  have hL : L≤L*R := Nat.le_mul_of_pos_right _ hRpos
  have ha : A<P*S := hAL.trans_le (hL.trans hbig)
  have hb : B*R<P*S := (Nat.mul_lt_mul_of_pos_right hBL hRpos).trans_le hbig
  unfold Nat.ModEq at H
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at H
  rw [H,Nat.mul_comm B R] at hm
  exact hnR (scaleObstruction63 P U R B hp hRpos hB hBRU hm)

/-- In the high branch, comparison modulo p^3 already forces equality
    of the two small cross-products. -/
theorem highEqual64 (P S U R A B : Nat) (hp : 0<P) (hU : P.Coprime U)
    (hS : S∣P) (hR : R ≡ 1 [MOD S]) (ha : A<S) (hb : B<S)
    (hm : (1+P*U)^A ≡ (1+P*(R*U))^B [MOD P^3]) :
    A=B := by
  have H := (crossFirst64 P U R A B hp hU hm).of_dvd hS
  have H' := H.trans (by simpa using hR.mul_left B)
  unfold Nat.ModEq at H'
  simpa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using H'

#print axioms Stage64.cross64
#print axioms Stage64.crossLift64
#print axioms Stage64.lowGap64
#print axioms Stage64.highEqual64
end Stage64
