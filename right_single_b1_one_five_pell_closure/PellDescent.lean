import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightPellClosure

-- Parity-preserving descent: both norm forms, with integer coordinates.
theorem minus_descent_step (R C B x y : ℤ)
    (hC:0<C) (hB:0<B) (hR:R-C*B^2=1)
    (hx:1<x) (hy:0<y) (hEq:R*x^2-C*y^2=1) :
    ∃ x' y' : ℤ, 0<x' ∧ x'<x ∧ x'%2=x%2 ∧ R*x'^2-C*y'^2=1 := by
  let A := 2*R-1
  let x' := A*x-2*C*B*y
  let y' := A*y-2*R*B*x
  have hRB : 0<C*B^2 := by positivity
  have hRp : 1<R := by linarith
  have hAp : 0<A := by dsimp[A]; omega
  have hA : A^2-4*R*C*B^2=1 := by
    dsimp[A]
    linear_combination 4*R*hR
  have hnorm : R*x'^2-C*y'^2=(A^2-4*R*C*B^2)*(R*x^2-C*y^2) := by
    dsimp[x',y']
    ring
  have hEq' : R*x'^2-C*y'^2=1 := by rw[hnorm,hA,hEq]; norm_num
  have hsq : (A*x)^2-(2*C*B*y)^2=x^2+4*C*B^2 := by
    linear_combination x^2*hA+4*C*B^2*hEq
  have hAx : 0<A*x := by positivity
  have hBy : 0<2*C*B*y := by positivity
  have hpos : 0<x^2+4*C*B^2 := by positivity
  have hAxgt : 2*C*B*y < A*x := by
    by_contra! hle
    have hh := mul_le_mul hle hle (le_of_lt hAx) (le_of_lt hBy)
    nlinarith only [hh,hsq,hpos]
  have hx'p : 0<x' := by dsimp[x']; linarith
  have hYsq : C*(y^2-(B*x)^2)=x^2-1 := by
    linear_combination x^2*hR-hEq
  have hxx : 0<x^2-1 := by
    have hh := mul_pos (show 0<x-1 by omega) (show 0<x+1 by omega)
    nlinarith only [hh]
  have hBx : 0<B*x := by positivity
  have hYgt : B*x<y := by
    by_contra! hle
    have hh := mul_le_mul hle hle (le_of_lt hy) (le_of_lt hBx)
    have hh' := mul_le_mul_of_nonneg_left hh (le_of_lt hC)
    nlinarith only [hh',hYsq,hxx]
  have hcmp := mul_lt_mul_of_pos_left hYgt (show 0<2*C*B by positivity)
  have heq : A*x-2*C*B*(B*x)=x := by
    dsimp[A]
    linear_combination 2*x*hR
  have hlt : x'<x := by
    dsimp[x']
    linarith
  have hpar : x'=x+2*((R-1)*x-C*B*y) := by dsimp[x',A]; ring
  exact ⟨x',y',hx'p,hlt,by rw[hpar]; omega,hEq'⟩

theorem minus_no_even_nat (R C B : ℤ)
    (hC:0<C) (hB:0<B) (hR:R-C*B^2=1) (n : ℕ) :
    ∀ y : ℤ, 0<n → n%2=0 → R*(n:ℤ)^2-C*y^2=1 → False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hn he hy
    have hnx : 1<(n:ℤ) := by omega
    have hRB : 0<C*B^2 := by positivity
    have hRp : 1<R := by linarith
    have hyne : y≠0 := by
      intro hz
      have hh : 1<(n:ℤ)^2 := by
        have hp := mul_pos (show 0<(n:ℤ)-1 by omega) (show 0<(n:ℤ)+1 by omega)
        nlinarith only [hp]
      have hprod := mul_lt_mul_of_pos_left hh (show 0<R by omega)
      rw[hz] at hy
      nlinarith only [hy,hprod,hRp]
    let y0 := if 0<y then y else -y
    have hy0 : 0<y0 := by dsimp[y0]; split <;> omega
    have hEq0 : R*(n:ℤ)^2-C*y0^2=1 := by
      dsimp[y0]
      split <;> nlinarith only [hy]
    obtain ⟨x',y',hx'p,hx'lt,hpar,hEq'⟩ :=
      minus_descent_step R C B (n:ℤ) y0 hC hB hR hnx hy0 hEq0
    let k := x'.toNat
    have hcast : (k:ℤ)=x' := by dsimp[k]; exact Int.toNat_of_nonneg (le_of_lt hx'p)
    have hklt : k<n := by omega
    have hkpos : 0<k := by omega
    have hkeven : k%2=0 := by omega
    exact ih k hklt y' hkpos hkeven (by rw[hcast]; exact hEq')

theorem minus_no_even (R C B x y : ℤ)
    (hC:0<C) (hB:0<B) (hR:R-C*B^2=1)
    (hx:0<x) (he:x%2=0) (hEq:R*x^2-C*y^2=1) : False := by
  let n := x.toNat
  have hcast : (n:ℤ)=x := by dsimp[n]; exact Int.toNat_of_nonneg (le_of_lt hx)
  exact minus_no_even_nat R C B hC hB hR n y (by omega) (by omega)
    (by rw[hcast]; exact hEq)

theorem plus_descent_step (R C B x y : ℤ)
    (hC:1<C) (hB:0<B) (hRpos:0<R) (hR:C*B^2-R=1)
    (hx:1<x) (hy:0<y) (he:x%2=0) (hEq:C*y^2-R*x^2=1) :
    ∃ x' y' : ℤ, 0<x' ∧ x'<x ∧ x'%2=0 ∧ C*y'^2-R*x'^2=1 := by
  let A:=2*R+1
  let z:=A*x-2*C*B*y
  let t:=A*y-2*R*B*x
  have hA : A^2-4*R*C*B^2=1 := by
    dsimp[A]
    linear_combination -4*R*hR
  have hnorm : C*t^2-R*z^2=(A^2-4*R*C*B^2)*(C*y^2-R*x^2) := by
    dsimp[z,t]
    ring
  have hEq' : C*t^2-R*z^2=1 := by rw[hnorm,hA,hEq]; norm_num
  have hsq : (C*B*y)^2-(R*x)^2=R*x^2+R+1 := by
    linear_combination C*y^2*hR+(R+1)*hEq
  have hRX : 0<R*x := by positivity
  have hBY : 0<C*B*y := by positivity
  have hRHS : 0<R*x^2+R+1 := by positivity
  have hgt : R*x<C*B*y := by
    by_contra! hle
    have hh := mul_le_mul hle hle (le_of_lt hBY) (le_of_lt hRX)
    nlinarith only [hh,hsq,hRHS]
  have hzlt : z<x := by
    dsimp[z,A]
    linarith
  have hYsq : C*((B*x)^2-y^2)=x^2-1 := by
    linear_combination x^2*hR-hEq
  have hxx : 0<x^2-1 := by
    have hh := mul_pos (show 0<x-1 by omega) (show 0<x+1 by omega)
    nlinarith only [hh]
  have hBx : 0<B*x := by positivity
  have hylt : y<B*x := by
    by_contra! hle
    have hh := mul_le_mul hle hle (le_of_lt hBx) (le_of_lt hy)
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤C by omega)
    nlinarith only [hh',hYsq,hxx]
  have hcmp := mul_lt_mul_of_pos_left hylt (show 0<2*C*B by positivity)
  have heq : A*x-2*C*B*(B*x)= -x := by
    dsimp[A]
    linear_combination -2*x*hR
  have hzgt : -x<z := by dsimp[z]; linarith
  have hzne : z≠0 := by
    intro hz
    rw[hz] at hEq'
    by_cases ht:t=0
    · rw[ht] at hEq'; norm_num at hEq'
    · have hp : 1≤t^2 := by
        have ht' : 1≤t ∨ t≤ -1 := by omega
        rcases ht' with h|h
        · have hh := mul_nonneg (show 0≤t-1 by omega) (show 0≤t+1 by omega)
          nlinarith
        · have hh := mul_nonneg (show 0≤ -t-1 by omega) (show 0≤ -t+1 by omega)
          nlinarith
      have hm := mul_le_mul_of_nonneg_left hp (show 0≤C by omega)
      nlinarith only [hm,hC,hEq']
  have hzpar : z%2=0 := by
    have hzformula : z=x+2*(R*x-C*B*y) := by dsimp[z,A]; ring
    rw[hzformula]
    omega
  by_cases hz:0<z
  · exact ⟨z,t,hz,hzlt,hzpar,hEq'⟩
  · refine ⟨-z,t,by omega,by omega,by omega,?_⟩
    nlinarith only [hEq']

theorem plus_no_even_nat (R C B : ℤ)
    (hC:1<C) (hB:0<B) (hRpos:0<R) (hR:C*B^2-R=1) (n : ℕ) :
    ∀ y : ℤ, 0<n → n%2=0 → C*y^2-R*(n:ℤ)^2=1 → False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hn he hy
    have hnx : 1<(n:ℤ) := by omega
    have hyne : y≠0 := by
      intro hz
      have hp : 0≤R*(n:ℤ)^2 := by positivity
      rw[hz] at hy
      nlinarith only [hy,hp]
    let y0 := if 0<y then y else -y
    have hy0 : 0<y0 := by dsimp[y0]; split <;> omega
    have hEq0 : C*y0^2-R*(n:ℤ)^2=1 := by
      dsimp[y0]
      split <;> nlinarith only [hy]
    obtain ⟨x',y',hx'p,hx'lt,hpar,hEq'⟩ :=
      plus_descent_step R C B (n:ℤ) y0 hC hB hRpos hR hnx hy0 (by omega) hEq0
    let k := x'.toNat
    have hcast : (k:ℤ)=x' := by dsimp[k]; exact Int.toNat_of_nonneg (le_of_lt hx'p)
    have hklt : k<n := by omega
    have hkpos : 0<k := by omega
    have hkeven : k%2=0 := by omega
    exact ih k hklt y' hkpos hkeven (by rw[hcast]; exact hEq')

theorem plus_no_even (R C B x y : ℤ)
    (hC:1<C) (hB:0<B) (hRpos:0<R) (hR:C*B^2-R=1)
    (hx:0<x) (he:x%2=0) (hEq:C*y^2-R*x^2=1) : False := by
  let n := x.toNat
  have hcast : (n:ℤ)=x := by dsimp[n]; exact Int.toNat_of_nonneg (le_of_lt hx)
  exact plus_no_even_nat R C B hC hB hRpos hR n y (by omega) (by omega)
    (by rw[hcast]; exact hEq)

theorem both_exponents_decrease (c d e f g a : ℕ)
    (hc:c%2=0) (hd:d%2=1) (he:e%2=1) (hf:f%2=0)
    (hg:g%2=0) (ha:a%2=1)
    (h3:g=min c e) (hC:a=min d f) :
    c<e ∧ d<f := by omega

theorem force_y_even_odd (c d e f g a : ℕ)
    (hc:c%2=0) (hd:d%2=1)
    (hy:(e+f)%2=1)
    (hg:g%2=0) (ha:a%2=1)
    (h3:c≠e → g=min c e)
    (hC:d≠f → a=min d f)
    (hGrowth: ¬(c≤e ∧ d≤f)) :
    e%2=0 ∧ f%2=1 := by
  by_cases h : e%2=0
  · exact ⟨h,by omega⟩
  · have he:e%2=1 := by omega
    have hf:f%2=0 := by omega
    have hg' := h3 (by omega)
    have ha' := hC (by omega)
    have hh := both_exponents_decrease c d e f g a hc hd he hf hg ha hg' ha'
    exact (hGrowth ⟨le_of_lt hh.1,le_of_lt hh.2⟩).elim

theorem squareclass_comparison (P Q : ℕ) (c d e f : ℕ)
    (hP:0<P) (hQ:0<Q) (h: P^e*Q^f < P^c*Q^d) :
    ¬(c≤e ∧ d≤f) := by
  intro hh
  have hp : P^c≤P^e := pow_le_pow_right₀ (by omega : 1≤P) hh.1
  have hq : Q^d≤Q^f := pow_le_pow_right₀ (by omega : 1≤Q) hh.2
  exact (not_lt_of_ge (Nat.mul_le_mul hp hq)) h

theorem residue7_left : ∀ c d : Fin 2,
    (3^c.val*7^d.val : ℕ)%8=7 →
    c.val=0 ∧ d.val=1 := by decide

theorem residue3_left : ∀ e f : Fin 2,
    (3^e.val*7^f.val : ℕ)%4=3 →
    (e.val+f.val)%2=1 := by decide

theorem quad_mask5 : ∀ C : ZMod 5, ∀ c d : Fin 4,
    c.val%2=0 → d.val%2=1 → (3:ZMod 5)^c.val*C^d.val=1 →
    C=1 ∨ C=4 := by decide

theorem u_even_mask5 : ∀ C : ZMod 5, ∀ u e f : Fin 4,
    (C=1 ∨ C=4) → e.val%2=0 → f.val%2=1 →
    (2:ZMod 5)^u.val*3^e.val*C^f.val=1 →
    u.val%2=0 := by decide

theorem squareclass_powers (C u e f : ℤ) :
    C*(u*e*f)^2=u^2*e^2*C*f^2 := by ring

theorem left_u2_five_repair : ∀ a : Fin 4,
    a.val%2=1 → (4:ZMod 5)*(-1:ZMod 5)^a.val+1≠0 := by decide

#print axioms minus_descent_step
#print axioms minus_no_even_nat
#print axioms minus_no_even
#print axioms plus_descent_step
#print axioms plus_no_even_nat
#print axioms plus_no_even
#print axioms both_exponents_decrease
#print axioms force_y_even_odd
#print axioms squareclass_comparison
#print axioms residue7_left
#print axioms residue3_left
#print axioms quad_mask5
#print axioms u_even_mask5
#print axioms squareclass_powers
#print axioms left_u2_five_repair

-- General descent using an arbitrary smaller positive solution as pivot.
-- The resulting coordinate is congruent to x up to sign modulo x0.
theorem plus_pivot_step (R C x0 y0 x y : ℤ)
    (hC:1<C) (hRp:0<R) (hx0:0<x0) (hy0:0<y0)
    (h0:C*y0^2-R*x0^2=1)
    (hx:x0<x) (hy:0<y) (hEq:C*y^2-R*x^2=1) :
    ∃ z t : ℤ, 0<z ∧ z<x ∧ C*t^2-R*z^2=1 ∧ (x0∣z → x0∣x) := by
  let A:=2*R*x0^2+1
  let z:=A*x-2*C*x0*y0*y
  let t:=A*y-2*R*x0*y0*x
  have hxp : 0<x := by omega
  have hA : A^2-4*R*C*(x0*y0)^2=1 := by
    dsimp[A]
    linear_combination -4*R*x0^2*h0
  have hnorm : C*t^2-R*z^2=(A^2-4*R*C*(x0*y0)^2)*(C*y^2-R*x^2) := by
    dsimp[z,t]
    ring
  have hEq' : C*t^2-R*z^2=1 := by rw[hnorm,hA,hEq]; norm_num
  have hsq :
      (C*x0*y0*y)^2-(R*x0^2*x)^2=R*x0^4+R*x0^2*x^2+x0^2 := by
    linear_combination C*x0^2*y^2*h0+(R*x0^4+x0^2)*hEq
  have hRx : 0<R*x0^2*x := by positivity
  have hCy : 0<C*x0*y0*y := by positivity
  have hRHS : 0<R*x0^4+R*x0^2*x^2+x0^2 := by positivity
  have hgt : R*x0^2*x<C*x0*y0*y := by
    by_contra! hle
    have hh := mul_le_mul hle hle (le_of_lt hCy) (le_of_lt hRx)
    nlinarith only [hh,hsq,hRHS]
  have hzlt : z<x := by
    dsimp[z,A]
    linarith
  have hYsq : C*((y0*x)^2-(x0*y)^2)=x^2-x0^2 := by
    linear_combination x^2*h0-x0^2*hEq
  have hxx : 0<x^2-x0^2 := by
    have hh := mul_pos (show 0<x-x0 by omega) (show 0<x+x0 by omega)
    nlinarith only [hh]
  have hYX : 0<y0*x := by positivity
  have hXY : 0<x0*y := by positivity
  have hylt : x0*y<y0*x := by
    by_contra! hle
    have hh := mul_le_mul hle hle (le_of_lt hYX) (le_of_lt hXY)
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤C by omega)
    nlinarith only [hh',hYsq,hxx]
  have hcmp := mul_lt_mul_of_pos_left hylt (show 0<2*C*y0 by positivity)
  have heq : A*x-2*C*y0*(y0*x)= -x := by
    dsimp[A]
    linear_combination -2*x*h0
  have hzgt : -x<z := by dsimp[z]; linarith
  have hzne : z≠0 := by
    intro hz
    rw[hz] at hEq'
    by_cases ht:t=0
    · rw[ht] at hEq'; norm_num at hEq'
    · have hp : 1≤t^2 := by
        have ht' : 1≤t ∨ t≤ -1 := by omega
        rcases ht' with h|h
        · have hh := mul_nonneg (show 0≤t-1 by omega) (show 0≤t+1 by omega)
          nlinarith
        · have hh := mul_nonneg (show 0≤ -t-1 by omega) (show 0≤ -t+1 by omega)
          nlinarith
      have hm := mul_le_mul_of_nonneg_left hp (show 0≤C by omega)
      nlinarith only [hm,hC,hEq']
  have hzformula : z=x+x0*(2*R*x0*x-2*C*y0*y) := by dsimp[z,A]; ring
  have hdiv : x0∣z → x0∣x := by
    intro hh
    obtain ⟨k,hk⟩ := hh
    refine ⟨k-(2*R*x0*x-2*C*y0*y),?_⟩
    linear_combination hk-hzformula
  by_cases hz:0<z
  · exact ⟨z,t,hz,hzlt,hEq',hdiv⟩
  · refine ⟨-z,t,by omega,by omega,by nlinarith only [hEq'],?_⟩
    intro hh
    obtain ⟨k,hk⟩ := hh
    exact hdiv ⟨-k,by linarith⟩

theorem minimal_plus_divides (R C x0 y0 : ℤ)
    (hC:1<C) (hRp:0<R) (hx0:0<x0) (hy0:0<y0)
    (h0:C*y0^2-R*x0^2=1)
    (hmin:∀ x y : ℤ, 0<x → C*y^2-R*x^2=1 → x0≤x)
    (n : ℕ) :
    ∀ y : ℤ, 0<n → C*y^2-R*(n:ℤ)^2=1 → x0∣(n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hn he
    have hpmn := hmin n y (by omega) he
    by_cases hsame:(n:ℤ)=x0
    · rw[hsame]
    · have hnx : x0<(n:ℤ) := by omega
      have hyne : y≠0 := by
        intro hz
        have hp : 0≤R*(n:ℤ)^2 := by positivity
        rw[hz] at he
        nlinarith only [he,hp]
      let y1 := if 0<y then y else -y
      have hy1 : 0<y1 := by dsimp[y1]; split <;> omega
      have hEq1 : C*y1^2-R*(n:ℤ)^2=1 := by
        dsimp[y1]
        split <;> nlinarith only [he]
      obtain ⟨z,t,hzp,hzlt,hEqz,hdiv⟩ :=
        plus_pivot_step R C x0 y0 (n:ℤ) y1 hC hRp hx0 hy0 h0 hnx hy1 hEq1
      let k:=z.toNat
      have hcast:(k:ℤ)=z := by dsimp[k]; exact Int.toNat_of_nonneg (le_of_lt hzp)
      have hklt:k<n := by omega
      have hkp:0<k := by omega
      have hd:x0∣(k:ℤ) := ih k hklt t hkp (by rw[hcast]; exact hEqz)
      exact hdiv (by rwa[hcast] at hd)

theorem plus_coprime_mixed (R C : ℤ) (x1 x2 : ℕ) (y1 y2 : ℤ)
    (hC:1<C) (hRp:0<R) (hx1:0<x1) (hx2:0<x2) (he:x2%2=0)
    (hcop:Nat.Coprime x1 x2)
    (h1:C*y1^2-R*(x1:ℤ)^2=1)
    (h2:C*y2^2-R*(x2:ℤ)^2=1) : False := by
  classical
  let S : ℕ→Prop := fun n => 0<n ∧ ∃ y:ℤ,C*y^2-R*(n:ℤ)^2=1
  have hEx : ∃ n,S n := ⟨x1,hx1,y1,h1⟩
  let n:=Nat.find hEx
  have hspec : S n := Nat.find_spec hEx
  obtain ⟨hnp,y,hy⟩ := hspec
  have hmin : ∀ x y:ℤ,0<x → C*y^2-R*x^2=1 → (n:ℤ)≤x := by
    intro x y hx heq
    let k:=x.toNat
    have hcast:(k:ℤ)=x := by dsimp[k]; exact Int.toNat_of_nonneg (le_of_lt hx)
    have hkp:0<k := by omega
    have hkS : S k := ⟨hkp,y,by rw[hcast]; exact heq⟩
    have hnle : n≤k := Nat.find_min' hEx hkS
    omega
  have hyne:y≠0 := by
    intro hz
    have hp : 0≤R*(n:ℤ)^2 := by positivity
    rw[hz] at hy
    nlinarith only [hy,hp]
  let y0:=if 0<y then y else -y
  have hy0:0<y0 := by dsimp[y0]; split <;> omega
  have h0:C*y0^2-R*(n:ℤ)^2=1 := by
    dsimp[y0]
    split <;> nlinarith only [hy]
  have hd1:(n:ℤ)∣(x1:ℤ) :=
    minimal_plus_divides R C n y0 hC hRp (by omega) hy0 h0 hmin x1 y1 hx1 h1
  have hd2:(n:ℤ)∣(x2:ℤ) :=
    minimal_plus_divides R C n y0 hC hRp (by omega) hy0 h0 hmin x2 y2 hx2 h2
  have hd1' : n∣x1 := by exact_mod_cast hd1
  have hd2' : n∣x2 := by exact_mod_cast hd2
  have hh := Nat.dvd_gcd hd1' hd2'
  have hgcd : Nat.gcd x1 x2=1 := hcop
  rw[hgcd] at hh
  have hn1 : n=1 := Nat.dvd_one.mp hh
  have hB : C*y0^2-R=1 := by
    rw[hn1] at h0
    norm_num at h0
    exact h0
  exact plus_no_even_nat R C y0 hC hy0 hRp hB x2 y2 hx2 he h2

#print axioms plus_pivot_step
#print axioms minimal_plus_divides
#print axioms plus_coprime_mixed

theorem minus_pivot_step (R C x0 y0 x y : ℤ)
    (hC:0<C) (hRp:1<R) (hx0:0<x0) (hy0:0<y0)
    (h0:R*x0^2-C*y0^2=1)
    (hx:x0<x) (hy:0<y) (hEq:R*x^2-C*y^2=1) :
    ∃ z t : ℤ, 0<z ∧ z<x ∧ R*z^2-C*t^2=1 ∧ (x0∣z → x0∣x) := by
  let A:=2*R*x0^2-1
  let z:=A*x-2*C*x0*y0*y
  let t:=A*y-2*R*x0*y0*x
  have hxp : 0<x := by omega
  have hRprod : 0<C*y0^2 := by positivity
  have hAp : 0<A := by dsimp[A]; linarith
  have hA : A^2-4*R*C*(x0*y0)^2=1 := by
    dsimp[A]
    linear_combination 4*R*x0^2*h0
  have hnorm : R*z^2-C*t^2=(A^2-4*R*C*(x0*y0)^2)*(R*x^2-C*y^2) := by
    dsimp[z,t]
    ring
  have hEq' : R*z^2-C*t^2=1 := by rw[hnorm,hA,hEq]; norm_num
  have hsq :
      (A*x)^2-(2*C*x0*y0*y)^2=x^2+4*C*(x0*y0)^2 := by
    linear_combination x^2*hA+4*C*(x0*y0)^2*hEq
  have hAx : 0<A*x := by positivity
  have hBy : 0<2*C*x0*y0*y := by positivity
  have hpos : 0<x^2+4*C*(x0*y0)^2 := by positivity
  have hAxgt : 2*C*x0*y0*y<A*x := by
    by_contra! hle
    have hh := mul_le_mul hle hle (le_of_lt hAx) (le_of_lt hBy)
    nlinarith only [hh,hsq,hpos]
  have hzp : 0<z := by dsimp[z]; linarith
  have hYsq : C*((x0*y)^2-(y0*x)^2)=x^2-x0^2 := by
    linear_combination x^2*h0-x0^2*hEq
  have hxx : 0<x^2-x0^2 := by
    have hh := mul_pos (show 0<x-x0 by omega) (show 0<x+x0 by omega)
    nlinarith only [hh]
  have hYX : 0<y0*x := by positivity
  have hXY : 0<x0*y := by positivity
  have hYgt : y0*x<x0*y := by
    by_contra! hle
    have hh := mul_le_mul hle hle (le_of_lt hXY) (le_of_lt hYX)
    have hh' := mul_le_mul_of_nonneg_left hh (le_of_lt hC)
    nlinarith only [hh',hYsq,hxx]
  have hcmp := mul_lt_mul_of_pos_left hYgt (show 0<2*C*y0 by positivity)
  have heq : A*x-2*C*y0*(y0*x)=x := by
    dsimp[A]
    linear_combination 2*x*h0
  have hzlt : z<x := by dsimp[z]; linarith
  have hzformula : z= -x+x0*(2*R*x0*x-2*C*y0*y) := by dsimp[z,A]; ring
  have hdiv : x0∣z → x0∣x := by
    intro hh
    obtain ⟨k,hk⟩ := hh
    refine ⟨(2*R*x0*x-2*C*y0*y)-k,?_⟩
    linear_combination hzformula-hk
  exact ⟨z,t,hzp,hzlt,hEq',hdiv⟩

theorem minimal_minus_divides (R C x0 y0 : ℤ)
    (hC:0<C) (hRp:1<R) (hx0:0<x0) (hy0:0<y0)
    (h0:R*x0^2-C*y0^2=1)
    (hmin:∀ x y : ℤ, 0<x → R*x^2-C*y^2=1 → x0≤x)
    (n : ℕ) :
    ∀ y : ℤ, 0<n → R*(n:ℤ)^2-C*y^2=1 → x0∣(n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hn he
    have hpmn := hmin n y (by omega) he
    by_cases hsame:(n:ℤ)=x0
    · rw[hsame]
    · have hnx : x0<(n:ℤ) := by omega
      have hyne : y≠0 := by
        intro hz
        have hsq : 1≤(n:ℤ)^2 := by
          have hp := mul_nonneg (show 0≤(n:ℤ)-1 by omega) (show 0≤(n:ℤ)+1 by omega)
          nlinarith only [hp]
        have hp := mul_le_mul_of_nonneg_left hsq (show 0≤R by omega)
        rw[hz] at he
        nlinarith only [he,hp,hRp]
      let y1 := if 0<y then y else -y
      have hy1 : 0<y1 := by dsimp[y1]; split <;> omega
      have hEq1 : R*(n:ℤ)^2-C*y1^2=1 := by
        dsimp[y1]
        split <;> nlinarith only [he]
      obtain ⟨z,t,hzp,hzlt,hEqz,hdiv⟩ :=
        minus_pivot_step R C x0 y0 (n:ℤ) y1 hC hRp hx0 hy0 h0 hnx hy1 hEq1
      let k:=z.toNat
      have hcast:(k:ℤ)=z := by dsimp[k]; exact Int.toNat_of_nonneg (le_of_lt hzp)
      have hklt:k<n := by omega
      have hkp:0<k := by omega
      have hd:x0∣(k:ℤ) := ih k hklt t hkp (by rw[hcast]; exact hEqz)
      exact hdiv (by rwa[hcast] at hd)

theorem minus_coprime_mixed (R C : ℤ) (x1 x2 : ℕ) (y1 y2 : ℤ)
    (hC:0<C) (hRp:1<R) (hx1:0<x1) (hx2:0<x2) (he:x2%2=0)
    (hcop:Nat.Coprime x1 x2)
    (h1:R*(x1:ℤ)^2-C*y1^2=1)
    (h2:R*(x2:ℤ)^2-C*y2^2=1) : False := by
  classical
  let S : ℕ→Prop := fun n => 0<n ∧ ∃ y:ℤ,R*(n:ℤ)^2-C*y^2=1
  have hEx : ∃ n,S n := ⟨x1,hx1,y1,h1⟩
  let n:=Nat.find hEx
  have hspec : S n := Nat.find_spec hEx
  obtain ⟨hnp,y,hy⟩ := hspec
  have hmin : ∀ x y:ℤ,0<x → R*x^2-C*y^2=1 → (n:ℤ)≤x := by
    intro x y hx heq
    let k:=x.toNat
    have hcast:(k:ℤ)=x := by dsimp[k]; exact Int.toNat_of_nonneg (le_of_lt hx)
    have hkp:0<k := by omega
    have hkS : S k := ⟨hkp,y,by rw[hcast]; exact heq⟩
    have hnle : n≤k := Nat.find_min' hEx hkS
    omega
  have hyne:y≠0 := by
    intro hz
    have hsq : 1≤(n:ℤ)^2 := by
      have hp := mul_nonneg (show 0≤(n:ℤ)-1 by omega) (show 0≤(n:ℤ)+1 by omega)
      nlinarith only [hp]
    have hp := mul_le_mul_of_nonneg_left hsq (show 0≤R by omega)
    rw[hz] at hy
    nlinarith only [hy,hp,hRp]
  let y0:=if 0<y then y else -y
  have hy0:0<y0 := by dsimp[y0]; split <;> omega
  have h0:R*(n:ℤ)^2-C*y0^2=1 := by
    dsimp[y0]
    split <;> nlinarith only [hy]
  have hd1:(n:ℤ)∣(x1:ℤ) :=
    minimal_minus_divides R C n y0 hC hRp (by omega) hy0 h0 hmin x1 y1 hx1 h1
  have hd2:(n:ℤ)∣(x2:ℤ) :=
    minimal_minus_divides R C n y0 hC hRp (by omega) hy0 h0 hmin x2 y2 hx2 h2
  have hd1' : n∣x1 := by exact_mod_cast hd1
  have hd2' : n∣x2 := by exact_mod_cast hd2
  have hh := Nat.dvd_gcd hd1' hd2'
  have hgcd : Nat.gcd x1 x2=1 := hcop
  rw[hgcd] at hh
  have hn1 : n=1 := Nat.dvd_one.mp hh
  have hB : R-C*y0^2=1 := by
    rw[hn1] at h0
    norm_num at h0
    exact h0
  exact minus_no_even_nat R C y0 hC hy0 hB x2 y2 hx2 he h2

theorem left_same_odd_squareclass : ∀ C c d e f : Fin 4,
    (C.val=1 ∨ C.val=3) →
    (3^c.val*C.val^d.val:ℕ)%4=1 →
    (3^e.val*C.val^f.val:ℕ)%4=1 →
    (c.val%2=1 ∨ d.val%2=1) →
    (e.val%2=1 ∨ f.val%2=1) →
    c.val%2=e.val%2 ∧ d.val%2=f.val%2 := by decide

theorem left_equal_mersenne24 :
    (2^24-1:ℕ)=3^2*5*7*13*17*241 := by decide

theorem left_equal_mersenne12 :
    (2^12-1:ℕ)=3^2*5*7*13 := by decide

theorem left_equal24_no_r : ∀ p : Fin 242,
    (p.val=3 ∨ p.val=5 ∨ p.val=7 ∨ p.val=13 ∨ p.val=17 ∨ p.val=241) →
    p.val%8=7 → p.val%3=2 → False := by
  intro p h h8 h3
  rcases h with h|h|h|h|h|h <;> omega

theorem left_center_pair_no_seven : ∀ a b : Fin 2,
    (1^a.val*3^b.val:ℕ)%8≠7 := by decide

#print axioms minus_pivot_step
#print axioms minimal_minus_divides
#print axioms minus_coprime_mixed
#print axioms left_same_odd_squareclass
#print axioms left_equal_mersenne24
#print axioms left_equal_mersenne12
#print axioms left_equal24_no_r
#print axioms left_center_pair_no_seven

end RightPellClosure
