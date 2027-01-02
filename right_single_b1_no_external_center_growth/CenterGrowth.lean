import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightCenterGrowth

theorem pow_period {M : Type*} [Monoid M] (x : M) (d n : ℕ)
    (h : x^d=1) : x^n=x^(n%d) := by
  calc
    x^n = x^(n%d+d*(n/d)) := by rw [Nat.mod_add_div]
    _ = x^(n%d) := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem mersenne_mod5 (p : ZMod 5) (c : ℕ)
    (hp : p=1 ∨ p=2) (hc:c%4=1) :
    p^c+2≠0 := by
  rcases hp with h|h
  · rw[h,one_pow]; decide
  · rw[h,pow_period (2:ZMod 5) 4 c (by decide),hc]; decide

theorem fermat_sum5 : (5^5-1 : ℕ)/4=11*71 := by decide
theorem mersenne3_sum : (3^5+1 : ℕ)/4=61 := by decide
theorem fermat3_sum : (3^3-1 : ℕ)/2=13 := by decide
theorem center61 : (2*61-1 : ℕ)=11^2 := by decide

theorem centre_group_odd_forbidden (i j k h : ℕ)
    (hi:i%2=1) (hj:j%2=1) (hk:k%2=0) (hh:h%2=0) :
    i≠k ∧ j≠h := by omega

theorem center_same_factor_table : ∀ a b : Fin 2,
    (5:ZMod 8)^a.val*(7:ZMod 8)^b.val=7 →
    a.val=0 ∧ b.val=1 := by decide

theorem center_group_residue_one : ∀ a b : Fin 2,
    (5:ZMod 8)^a.val*(7:ZMod 8)^b.val=1 →
    a.val=0 ∧ b.val=0 := by decide

theorem centre_never_five_order_two (t : Fin 8) :
    t.val=3 ∨ t.val=7 ∨ t.val=1 → t.val≠5 := by omega

theorem powers_3_5_even : ∀ a b : Fin 2,
    (3:ZMod 8)^a.val*(5:ZMod 8)^b.val=1 →
    a.val=0 ∧ b.val=0 := by decide

theorem powers_3_7_seven : ∀ a b : Fin 2,
    (3:ZMod 8)^a.val*(7:ZMod 8)^b.val=7 →
    a.val=0 ∧ b.val=1 := by decide

theorem powers_3_7_three : ∀ a b : Fin 2,
    (3:ZMod 8)^a.val*(7:ZMod 8)^b.val=3 →
    a.val=1 ∧ b.val=0 := by decide

theorem powers_5_3_five : ∀ a b : Fin 2,
    (5:ZMod 8)^a.val*(3:ZMod 8)^b.val=5 →
    a.val=1 ∧ b.val=0 := by decide

theorem powers_5_t_five : ∀ t : ZMod 8, ∀ a b : Fin 2,
    (t=1 ∨ t=3) → (5:ZMod 8)^a.val*t^b.val=5 →
    a.val=1 := by decide

theorem five_one_ne_seven : ∀ a b : Fin 2,
    (5:ZMod 8)^a.val*(1:ZMod 8)^b.val≠7 := by decide

theorem grouped_3_mod3 (x : ZMod 3)
    (h : x=2) : x≠1 := by rw[h]; decide

-- Exact square-zero binomial expansion used for mod 9 arithmetic.
theorem squarezero_binomial {R : Type*} [CommRing R] (z : R)
    (hz:z*z=0) (n : ℕ) :
    (1+z)^n=1+(n:R)*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1+(n:R)*z)*(1+z)
          = 1+((n:R)+1)*z+(n:R)*(z*z) := by ring
      _ = 1+((n:R)+1)*z := by rw[hz,mul_zero,add_zero]

theorem mod9_binomial (x : ZMod 9) (n : ℕ) :
    (1+6*x)^n=1+6*(n:ZMod 9)*x := by
  have hz : (6*x)*(6*x)=0 := by
    calc
      (6*x)*(6*x)=(36:ZMod 9)*x*x := by ring
      _=0 := by rw [show (36:ZMod 9)=0 by decide,zero_mul,zero_mul]
  rw [squarezero_binomial (6*x) hz n]
  ring

theorem mod9_a_table : ∀ a x : Fin 9,
    x.val%3≠0 → (6+6*a.val*x.val)%9=6 → a.val%3=0 := by decide

theorem mod9_eta_table : ∀ n x : Fin 9,
    n.val%3=1 → (3+6*n.val*x.val)%9=0 → x.val%3=1 := by decide

theorem odd_sum_dvd {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    x+y ∣ x^(2*n+1)+y^(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨x^2*k+(y-x)*y^(2*n+1),?_⟩
    calc
      x^(2*(n+1)+1)+y^(2*(n+1)+1) = x^(2*n+1)*x^2+y^(2*n+1)*y^2 := by
        rw [show 2*(n+1)+1=(2*n+1)+2 by omega, pow_add x (2*n+1) 2, pow_add y (2*n+1) 2]
      _
       = x^2*(x^(2*n+1)+y^(2*n+1))+(x+y)*(y-x)*y^(2*n+1) := by ring
      _ = (x+y)*(x^2*k+(y-x)*y^(2*n+1)) := by rw[hk]; ring

theorem norm_square_binding (r B T A : ℤ)
    (hT:T=1 ∨ T= -1) (hR:4*r=T^2+3*B^2) (hr:r=15*A+1) :
    B^2-1=20*A := by
  rcases hT with h|h <;> rw[h] at hR <;> nlinarith only [hR,hr]

theorem split_square (B A : ℤ) (h : B^2-1=20*A) :
    (B-1)*(B+1)=20*A := by linear_combination h

theorem adjacent_ten (a b : ℤ) (h:a=10 ∨ b=10)
    (hd:a-b=2 ∨ b-a=2) :
    (a=8 ∨ a=12) ∨ (b=8 ∨ b=12) := by omega

theorem power_two_eight_twelve (u : ℕ) (hu:2≤u)
    (h:(2:ℕ)^(u+1)=8 ∨ (2:ℕ)^(u+1)=12) :
    u=2 := by
  by_contra hn
  obtain ⟨k,hk⟩ : ∃ k:ℕ, u=3+k := ⟨u-3,by omega⟩
  have hh : u+1=4+k := by omega
  rw [hh,pow_add] at h
  norm_num at h
  have hpos : 0 < (2:ℕ)^k := by positivity
  omega

theorem centre_growth_forced (x y e : ℕ) (hx:x%2=1)
    (hy:y%2=0) (he:e%2=0) (heq:e=min x y) : y<x := by omega

theorem growth_at_three : ∀ p : Fin 8, ∀ a b : Fin 2,
    (p.val=1 ∨ p.val=7) →
    (3^b.val*p.val^a.val:ℕ)%8=7 →
    b.val=0 ∧ p.val=7 ∧ a.val=1 := by decide

theorem growth_at_five : ∀ q : Fin 8, ∀ a b : Fin 2,
    q.val≠5 → q.val%2=1 →
    (5^b.val*q.val^a.val:ℕ)%8=1 →
    b.val=0 := by decide

theorem left_q_after_growth : ∀ q : Fin 8, ∀ a : Fin 2,
    (q.val^a.val:ℕ)%8=1 → a.val=1 →
    q.val=1 := by decide

theorem m_fifteen_square_identity (P Q B D A C : ℤ) :
    (15*(3^2*B^2)*(5^2*D^2)*P*Q*A^2*C^2) =
       (45*B^2*A^2)*(75*D^2*C^2)*P*Q := by ring

theorem W_minus_P_mod16 : ∀ W : Fin 16, W+1=14 → W-1=12 := by decide

theorem W_plus_Q_mod16 : ∀ W : Fin 16, W-1=2 → W+1=4 := by decide

theorem W_P_orientation : ∀ W : Fin 16, W-1=14 → W+1=0 := by decide

theorem W_Q_orientation : ∀ W : Fin 16, W+1=2 → W-1=0 := by decide

#print axioms pow_period
#print axioms mersenne_mod5
#print axioms fermat_sum5
#print axioms mersenne3_sum
#print axioms fermat3_sum
#print axioms center61
#print axioms centre_group_odd_forbidden
#print axioms center_same_factor_table
#print axioms center_group_residue_one
#print axioms centre_never_five_order_two
#print axioms powers_3_5_even
#print axioms powers_3_7_seven
#print axioms powers_3_7_three
#print axioms powers_5_3_five
#print axioms powers_5_t_five
#print axioms five_one_ne_seven
#print axioms grouped_3_mod3
#print axioms squarezero_binomial
#print axioms mod9_binomial
#print axioms mod9_a_table
#print axioms mod9_eta_table
#print axioms odd_sum_dvd
#print axioms norm_square_binding
#print axioms split_square
#print axioms adjacent_ten
#print axioms power_two_eight_twelve
#print axioms centre_growth_forced
#print axioms growth_at_three
#print axioms growth_at_five
#print axioms left_q_after_growth
#print axioms m_fifteen_square_identity
#print axioms W_minus_P_mod16
#print axioms W_plus_Q_mod16
#print axioms W_P_orientation
#print axioms W_Q_orientation

theorem large_eta_bound (W Z r : ℤ)
    (hW : 2≤W) (hr : 2*r=W^2+1) (hZ : 8*r^3≤Z) :
    W^2*(W+1)<Z-1 := by
  have hex : 8*r^3=(W^2+1)^3 := by
    calc
      8*r^3=(2*r)^3 := by ring
      _=(W^2+1)^3 := by rw[hr]
  have hWpos : 0<W := by omega
  have hWsq : 0<W^2 := by positivity
  have hdiff : W≤W^2 := by
    have hh := mul_nonneg (show 0≤W by omega) (show 0≤W-1 by omega)
    nlinarith only [hh]
  have hpoly : 0<W^4+3*W^2+2-W := by
    nlinarith only [sq_nonneg (W^2),hdiff,hWsq]
  have hmul := mul_pos hWsq hpoly
  nlinarith only [hZ,hex,hmul]

theorem K_minus_dvd (A W K Z : ℤ)
    (h1 : A^2∣W^2) (h2 : A^2∣Z-1) (hZ:Z=K*(W^2+1)) :
    A^2∣K-1 := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  refine ⟨y-K*x,?_⟩
  linear_combination hy-hZ-K*hx

theorem K_plus_dvd (B W K Z : ℤ)
    (h1 : B^2∣W^2) (h2 : B^2∣Z+1) (hZ:Z=K*(W^2+1)) :
    B^2∣K+1 := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  refine ⟨y-K*x,?_⟩
  linear_combination hy-hZ-K*hx

theorem positive_divisor_bound (A N : ℤ) (hA:0<A) (hN:0<N)
    (h:A∣N) : A≤N := by
  obtain ⟨k,hk⟩ := h
  have hkp : 1≤k := by
    by_contra! hh
    have hnon := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA) (show k≤0 by omega)
    linarith
  have hm := mul_le_mul_of_nonneg_left hkp (le_of_lt hA)
  linarith

theorem eta_one_minus_bound (A W K Z : ℤ)
    (hA:0<A) (hW:2≤W) (hK:A^2+1≤K) (hZ:Z=K*(W^2+1)) :
    A^2*(W-1)<Z-1 := by
  have hp : 0<W^2+1 := by positivity
  have hm := mul_le_mul_of_nonneg_right hK (le_of_lt hp)
  have hAw : 0<A^2 := by positivity
  have hdiff : 0<W^2-W := by
    have hh := mul_pos (show 0<W by omega) (show 0<W-1 by omega)
    nlinarith only [hh]
  have hpos := mul_pos hAw hdiff
  nlinarith only [hm,hpos,hZ,sq_nonneg W,hAw]

theorem eta_one_plus_bound (B W K Z : ℤ)
    (hB:5≤B) (hW:2≤W) (hK:B^2-1≤K) (hZ:Z=K*(W^2+1)) :
    B^2*(W+1)<Z+1 := by
  have hp : 0<W^2+1 := by positivity
  have hm := mul_le_mul_of_nonneg_right hK (le_of_lt hp)
  have hBsq : 2<B^2 := by nlinarith [sq_nonneg (B-5)]
  have hBsub : 0≤B^2-1 := by omega
  have hh := mul_le_mul_of_nonneg_left hW hBsub
  have hdiff : 0<(B^2-1)*W-B^2 := by nlinarith only [hh,hBsq]
  have hpos := mul_pos (show 0<W by omega) hdiff
  nlinarith only [hm,hpos,hZ]

theorem power_strict_exponent (p e a : ℕ) (hp:1<p)
    (h : p^e<p^a) : e<a := by
  by_contra! hle
  obtain ⟨k,hk⟩ : ∃ k:ℕ, e=a+k := ⟨e-a,by omega⟩
  rw [hk,pow_add] at h
  have hp1 : 0<p^k := by positivity
  have hh := Nat.mul_le_mul_left (p^a) (show 1≤p^k by omega)
  simp only [mul_one] at hh
  omega

theorem equal_left_valuation_impossible (X r L K : ℤ)
    (hX:X=L) (hr:r-1=K*L) (hL:0<L) (hK:1≤K)
    (hbig:r-1<X) : False := by
  have hh := mul_le_mul_of_nonneg_right hK (le_of_lt hL)
  linarith

#print axioms large_eta_bound
#print axioms K_minus_dvd
#print axioms K_plus_dvd
#print axioms positive_divisor_bound
#print axioms eta_one_minus_bound
#print axioms eta_one_plus_bound
#print axioms power_strict_exponent
#print axioms equal_left_valuation_impossible

end RightCenterGrowth
