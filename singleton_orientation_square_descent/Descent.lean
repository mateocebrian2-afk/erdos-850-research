import Mathlib.Tactic
namespace SingletonOrientation850

-- A primitive prime chosen for each eligible divisor has a distinct order.
theorem distinct_order_budget {I P : Type*} [Fintype I] [Fintype P]
    (f : I → P) (ord : P → ℕ) (idx : I → ℕ)
    (hi : Function.Injective idx) (h : ∀ i, ord (f i)=idx i) :
    Fintype.card I ≤ Fintype.card P := by
  apply Fintype.card_le_of_injective f
  intro i j hij
  apply hi
  rw [←h i,←h j,hij]

-- The only possible duplicate at a low singleton-minus orientation is
-- c=1 versus c=2 in the exceptional Mersenne case. Its centers are coprime.
theorem mersenne_centers_coprime (C : ℕ) (hC : C≥1) :
    Nat.gcd (2*C-1) (2*C^2-1)=1 := by
  have h1 : (2*C-1)*(2*C+1)=2*(2*C^2-1)+1 := by
    have ha : 2*C-1+1=2*C := by omega
    have hb : 2*C^2-1+1=2*C^2 := by
      have hpos : 0<C^2 := by positivity
      omega
    nlinarith
  let d := Nat.gcd (2*C-1) (2*C^2-1)
  have hl : d∣(2*C-1)*(2*C+1) :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hr : d∣2*(2*C^2-1) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  rw [h1] at hl
  have hd : d∣1 := by
    have h := Nat.dvd_sub hl hr
    simpa using h
  exact Nat.dvd_one.mp hd

-- If multiplicative order o divides 2a but not a, then o is even;
-- any multiple b of o is even. This is the upper exponent condition
-- in the swapped square-root factorization.
theorem even_order (o a b : ℕ) (ha : o∣2*a) (hna : ¬o∣a)
    (hb : o∣b) : b%2=0 := by
  by_cases ho : o%2=0
  · obtain ⟨j,hj⟩:=hb
    rw [hj,Nat.mul_mod,ho,zero_mul] <;> decide
  · have hoo : o%2=1 := by omega
    obtain ⟨k,hk⟩:=ha
    have hm := congrArg (fun z : ℕ => z%2) hk
    rw [Nat.mul_mod 2 a 2,Nat.mul_mod o k 2,hoo] at hm
    simp at hm
    have hk2 : k=2*(k/2) := by omega
    apply False.elim
    apply hna
    refine ⟨k/2,?_⟩
    rw [hk2] at hk
    nlinarith

theorem pow_period {R : Type*} [Monoid R] (x : R) (n k : ℕ)
    (h : x^k=1) : x^n=x^(n%k) := by
  calc
    x^n=x^(n%k+k*(n/k)) := by rw [Nat.mod_add_div]
    _=x^(n%k) := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem odd_square_mod8 : ∀ x : ZMod 8, x.val%2=1 → x^2=1 := by decide

theorem upper_even_mod8 (x : ZMod 8) (n : ℕ)
    (hx : x.val%2=1) (hn : n%2=0) : x^n=1 := by
  rw [pow_period x n 2 (odd_square_mod8 x hx),hn,pow_zero]

theorem lower_seven (x : ZMod 8) (n : ℕ)
    (hx : x.val%2=1) (h : x^n=7) : x=7 ∧ n%2=1 := by
  rw [pow_period x n 2 (odd_square_mod8 x hx)] at h
  by_cases hn : n%2=0
  · rw [hn,pow_zero] at h
    exact False.elim ((by decide : (1:ZMod 8)≠7) h)
  · have h1 : n%2=1 := by omega
    rw [h1,pow_one] at h
    exact ⟨h,h1⟩

-- At two swapped square roots, both upper endpoints have even
-- exponent. The lower bases must be 7 mod 8 and exponents odd.
theorem swapped_square_parities (D E : ZMod 8) (d e dp ep : ℕ)
    (hD : D.val%2=1) (hE : E.val%2=1)
    (he : e%2=0) (hdp : dp%2=0)
    (h1 : D^d+2=E^e) (h2 : E^ep+2=D^dp) :
    D=7 ∧ E=7 ∧ d%2=1 ∧ ep%2=1 := by
  have hU := upper_even_mod8 E e hE he
  have hV := upper_even_mod8 D dp hD hdp
  rw [hU] at h1
  rw [hV] at h2
  have hD7 : D^d=7 := by
    have hh : D^d=1-2 := eq_sub_of_add_eq h1
    rw [hh]
    decide
  have hE7 : E^ep=7 := by
    have hh : E^ep=1-2 := eq_sub_of_add_eq h2
    rw [hh]
    decide
  obtain ⟨hDa,hd⟩ := lower_seven D d hD hD7
  obtain ⟨hEb,hep⟩ := lower_seven E ep hE hE7
  exact ⟨hDa,hEb,hd,hep⟩

-- Quadratic reciprocity terminal step. The Legendre implications from
-- residues 7 mod 8 and the two gap equations are external hypotheses.
theorem reciprocity_terminal (l r : ℤ)
    (hl : l= -1) (hr : r= -1) (hrec : l*r= -1) : False := by
  rw [hl,hr] at hrec
  norm_num at hrec

-- The shifted determinant (f-1)c'-(f'-1)c is distinct from the ordinary
-- one. Their difference is the difference of the odd-prime exponents.
theorem shifted_det (f g c d : ℤ) :
    (f-1)*d-(g-1)*c=(f*d-g*c)+c-d := by ring

-- Exceptional roots in the even-center extension: only 3 and 9
-- share a support, and 5 divides just one of their centers.
theorem even_center_terminal :
    (3:ℕ)^2-1=8 ∧ (9:ℕ)^2-1=80 ∧ ¬5∣(8:ℕ) ∧ 5∣(80:ℕ) := by decide
theorem seven_order :
    (2:ZMod 7)^3=1 ∧ ∀ j : Fin 3, (2:ZMod 7)^j.val≠ -1 := by decide

#print axioms even_center_terminal
#print axioms seven_order
#print axioms distinct_order_budget
#print axioms mersenne_centers_coprime
#print axioms even_order
#print axioms pow_period
#print axioms odd_square_mod8
#print axioms upper_even_mod8
#print axioms lower_seven
#print axioms swapped_square_parities
#print axioms reciprocity_terminal
#print axioms shifted_det
end SingletonOrientation850
