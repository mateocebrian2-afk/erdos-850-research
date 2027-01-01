import Finitud850
import Inversa19
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
The archived stage 19 Padé proof is used here with only its algebraic
and arithmetic dependencies. The original Marco19 imports Libre850,
which would also import the older, unrelated native sieve.
-/
namespace Stage89
open Cubic850
set_option maxHeartbeats 1300000

/- Adapted from Marco19.lean. -/
section
def pa19 (X u r s : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (s+1), (-(X:ℤ))^i * ((r+s-i).choose r:ℤ) * ((u-r+i-1).choose i:ℤ)

def pb19 (X u r s : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (r+1), (X:ℤ)^i * (1+(X:ℤ))^(r-i) * ((r+s-i).choose s:ℤ) * ((u-r+i-1).choose i:ℤ)

def Pade19 : Prop :=
  ∀ {X u r s : ℕ}, 15 ≤ u → u = 2*(r+s)+1 → Odd s → u^2 < X →
    (X:ℤ)^(r+s+1) ∣ pa19 X u r s * (1+(X:ℤ))^u - pb19 X u r s ∧
    pa19 X u r s < 0 ∧ -pa19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^s ∧
    0 < pb19 X u r s ∧ pb19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^r
end

/- Adapted from Identidad19.lean. -/
section
namespace DirIdentity89

open Polynomial Finset

variable {R : Type*} [CommRing R]

def L (r s : ℕ) (f : R[X]) : R :=
  ∑ j ∈ range (s+1), f.coeff j * ((r+s-j).choose r : R)

private lemma L_sub (r s : ℕ) (f g : R[X]) :
    L r s (f-g) = L r s f - L r s g := by
  simp only [L, coeff_sub, sub_mul, sum_sub_distrib]

private lemma L_sum (r s : ℕ) (S : Finset ℕ) (f : ℕ → R[X]) :
    L r s (∑ i ∈ S, f i) = ∑ i ∈ S, L r s (f i) := by
  simp only [L, finset_sum_coeff, Finset.sum_mul]
  rw [sum_comm]

private lemma L_C_mul (r s : ℕ) (a : R) (f : R[X]) :
    L r s (C a * f) = a * L r s f := by
  simp only [L, coeff_C_mul, Finset.mul_sum, mul_assoc]

private lemma L_X_mul (r s : ℕ) (f : R[X]) :
    L r (s+1) (X*f) = L r s f := by
  unfold L
  rw [sum_range_succ']
  simp only [coeff_X_mul, coeff_X_mul_zero, zero_mul, add_zero, ← Nat.add_assoc,
    Nat.add_sub_add_right]

private lemma L_X_pow (r s i : ℕ) :
    L r s ((X : R[X])^i) = if i ∈ range (s+1) then ((r+s-i).choose r : R) else 0 := by
  simp only [L, coeff_X_pow, ite_mul, one_mul, zero_mul, sum_ite_eq']

/-- La diferencia finita de dos coeficientes adyacentes da el de la fila anterior. -/
private lemma L_sub_pow (r s i : ℕ) (hi : i ≤ r+s) :
    L r s ((1-X : R[X])^i) = ((r+s-i).choose s : R) := by
  induction i generalizing s with
  | zero =>
    rw [pow_zero, ← pow_zero (X : R[X]), L_X_pow, if_pos (by simp), Nat.sub_zero]
    have h := Nat.choose_symm (n := r+s) (k := s) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact congrArg Nat.cast h
  | succ i ih =>
    rw [pow_succ', sub_mul, one_mul, L_sub, ih s (by omega)]
    cases s with
    | zero => simp [L]
    | succ s =>
      rw [L_X_mul, ih s (by omega)]
      have h₁ : r+s.succ-(i+1) = r+s-i := by omega
      have h₂ : r+s.succ-i = (r+s-i).succ := by omega
      rw [h₁, h₂, Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_left]

def F (k n : ℕ) (y : R) : R :=
  ∑ i ∈ range (n+1), y^i * ((k+i-1).choose i : R)

/-- Expresar la misma inversa truncada utilizando las bases T y 1-T.
Aquí z es la inversa de 1+x. -/
private lemma transform (x z : R) (k n r : ℕ) (hk : 0 < k)
    (hx : x^(n+1) = 0) (hz : (1+x)*z = 1) :
    C ((1+x)^(r+k)) * F k n (C (-x)*X) =
    C ((1+x)^r) * F k n (C (x*z)*(1-X)) := by
  let t : R[X] := C (-x)*X
  let q : R[X] := C (x*z)*(1-X)
  have ht : t^(n+1) = 0 := by
    unfold t
    rw [mul_pow, ← map_pow, neg_pow, hx, mul_zero, map_zero, zero_mul]
  have hq : q^(n+1) = 0 := by
    unfold q
    rw [mul_pow, ← map_pow, mul_pow, hx, zero_mul, map_zero, zero_mul]
  have split : 1-t = (1-q)*C (1+x) := by
    have hm : (1+x)*(x*z) = x := by rw [mul_left_comm, hz, mul_one]
    unfold t q
    rw [mul_comm (1- _), mul_sub, mul_one, ← mul_assoc, ← map_mul, hm, map_add,
      map_one, map_neg]
    ring
  have h₁ : (1-t)^k * F k n t = 1 := inv19 t k n hk ht
  have h₂ : (1-q)^k * F k n q = 1 := inv19 q k n hk hq
  rw [split, mul_pow, mul_assoc] at h₁
  have h₃ : C (1+x)^k * F k n t = F k n q := by
    apply (isUnit_of_mul_eq_one _ _ h₂).mul_left_cancel
    exact h₁.trans h₂.symm
  rw [pow_add, map_mul, map_pow C (1+x) k, mul_assoc]
  exact congrArg (C ((1+x)^r) * ·) h₃

private lemma L_F (r s k : ℕ) (x : R) (f : R[X]) :
    L r s (F k (r+s) (C x * f)) =
      ∑ i ∈ range (r+s+1), x^i * L r s (f^i) * ((k+i-1).choose i : R) := by
  unfold F
  rw [L_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← map_pow, ← C_eq_natCast, mul_comm _ (C _), L_C_mul, L_C_mul,
    mul_comm]

private lemma left (r s k : ℕ) (x : R) :
    L r s (F k (r+s) (C (-x) * X)) =
      ∑ i ∈ range (s+1), (-x)^i * ((r+s-i).choose r : R) * ((k+i-1).choose i : R) := by
  rw [L_F]
  have h : range (s+1) ⊆ range (r+s+1) := range_mono (by omega)
  rw [← sum_subset h]
  · refine sum_congr rfl fun i hi => ?_
    rw [L_X_pow, if_pos hi]
  · intro i _ hi
    rw [L_X_pow, if_neg hi, mul_zero, zero_mul]

private lemma right (r s k : ℕ) (x z : R) (hz : (1+x)*z = 1) :
    (1+x)^r * L r s (F k (r+s) (C (x*z) * (1-X))) =
      ∑ i ∈ range (r+1), x^i * (1+x)^(r-i) * ((r+s-i).choose s : R) *
        ((k+i-1).choose i : R) := by
  rw [L_F, Finset.mul_sum]
  have h : range (r+1) ⊆ range (r+s+1) := range_mono (by omega)
  rw [← sum_subset h]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hc : (1+x)^r * (x*z)^i = x^i * (1+x)^(r-i) := by
      calc
        (1+x)^r * (x*z)^i = (1+x)^(r-i) * ((1+x)*(x*z))^i := by
          rw [mul_pow (1+x), ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [mul_left_comm (1+x) x z, hz, mul_one, mul_comm]
    rw [L_sub_pow r s i (by omega), ← mul_assoc, ← mul_assoc, hc]
  · intro i hi hn
    simp only [mem_range] at hi hn
    rw [L_sub_pow r s i (by omega), Nat.choose_eq_zero_of_lt (by omega : r+s-i < s)]
    simp

private lemma pade (x : R) (u r s : ℕ) (hu : r < u) (hx : x^(r+s+1) = 0) :
    (∑ i ∈ range (s+1), (-x)^i * ((r+s-i).choose r : R) *
      ((u-r+i-1).choose i : R)) * (1+x)^u =
    ∑ i ∈ range (r+1), x^i * (1+x)^(r-i) * ((r+s-i).choose s : R) *
      ((u-r+i-1).choose i : R) := by
  let z := F 1 (r+s) (-x)
  have hz : (1+x)*z = 1 := by
    have hn : (-x)^(r+s+1) = 0 := by rw [neg_pow, hx, mul_zero]
    have h := inv19 (-x) 1 (r+s) (by omega) hn
    rw [pow_one, sub_neg_eq_add] at h
    exact h
  have h := congrArg (L r s) (transform x z (u-r) (r+s) r (by omega) hx hz)
  rw [Nat.add_sub_of_le hu.le, L_C_mul, L_C_mul, left, right r s _ x z hz, mul_comm] at h
  exact h

end DirIdentity89

/-- La congruencia requiere únicamente r < u y no utiliza ninguna cota sobre X. -/
private theorem identidad19_lt {X u r s : ℕ} (hu : r < u) :
    (X:ℤ)^(r+s+1) ∣ pa19 X u r s * (1+(X:ℤ))^u - pb19 X u r s := by
  have hx : (X : ZMod (X^(r+s+1)))^(r+s+1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [pa19, pb19, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_pow,
    Int.cast_neg, Int.cast_natCast, Int.cast_add, Int.cast_one, sub_eq_zero]
  exact DirIdentity89.pade _ u r s hu hx

private theorem identidad19 {X u r s : ℕ} (hu : u = 2*(r+s)+1) :
    (X:ℤ)^(r+s+1) ∣ pa19 X u r s * (1+(X:ℤ))^u - pb19 X u r s :=
  identidad19_lt (by omega)
end

/- Adapted from Coef19.lean. -/
section
variable {X u r s i n : ℕ}

private def termA19 (X u r s i : ℕ) : ℤ :=
  (-(X:ℤ))^i * ((r+s-i).choose r:ℤ) * ((u-r+i-1).choose i:ℤ)

/-- The factor `X` more than offsets the drop in the first coefficient. -/
private theorem stepA19 (hX : r+s < X) (hi : i < s) :
    (r+s-i).choose r < X * (r+s-(i+1)).choose r := by
  have h := Nat.choose_mul_succ_eq (r+s-(i+1)) r
  rw [show r+s-(i+1)+1 = r+s-i by omega] at h
  calc
    _ ≤ (r+s-i).choose r * (r+s-i-r) := Nat.le_mul_of_pos_right _ (by omega)
    _ = (r+s-(i+1)).choose r * (r+s-i) := h.symm
    _ < (r+s-(i+1)).choose r * X :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    _ = _ := Nat.mul_comm _ _

private theorem pairA19 (hu : r < u) (hX : r+s < X) (hn : 2*n < s) :
    termA19 X u r s (2*n) + termA19 X u r s (2*n+1) < 0 := by
  have hstep := Nat.mul_lt_mul_of_pos_left (stepA19 hX hn)
    (Nat.pow_pos (by omega : 0 < X) (n:=2*n))
  rw [← Nat.mul_assoc,← pow_succ] at hstep
  have hp : 0 < (u-r+2*n-1).choose (2*n) := Nat.choose_pos (by omega)
  have hm : (u-r+2*n-1).choose (2*n) ≤ (u-r+(2*n+1)-1).choose (2*n+1) := by
    rw [show u-r+(2*n+1)-1 = (u-r+2*n-1).succ by omega,Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  have hlt := (Nat.mul_lt_mul_of_pos_right hstep hp).trans_le (Nat.mul_le_mul_left _ hm)
  have he : Even (2*n) := ⟨n,two_mul n⟩
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  simp only [termA19,he.neg_pow,ho.neg_pow,neg_mul]
  rw [← sub_eq_add_neg,sub_neg]
  exact_mod_cast hlt

private theorem negA19 (hu : r < u) (hs : Odd s) (hX : r+s < X) : pa19 X u r s < 0 := by
  have aux (n : ℕ) (hn : 2*n ≤ s+1) :
      ∑ i ∈ Finset.range (2*n), termA19 X u r s i ≤ 0 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,add_assoc]
      exact add_nonpos (ih (by omega)) (pairA19 (n:=m) hu hX (by omega)).le
  obtain ⟨n,hs⟩ := hs
  change ∑ i ∈ Finset.range (s+1), termA19 X u r s i < 0
  rw [show s+1 = 2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,add_assoc]
  exact add_neg_of_nonpos_of_neg (aux n (by omega)) (pairA19 hu hX (by omega))

private theorem posB19 (hu : r < u) (hX : 0 < X) : 0 < pb19 X u r s := by
  apply Finset.sum_pos _ ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ r)⟩
  intro i hi
  have hi := Finset.mem_range.mp hi
  have hp := Nat.choose_pos (by omega : s ≤ r+s-i)
  have hq := Nat.choose_pos (by omega : i ≤ u-r+i-1)
  positivity

/-- Common majorant after absorbing the power of `1+X`, if present. -/
private theorem coeff_bound19 {C k : ℕ} (hu : r < u) (hi : i ≤ r+s)
    (hc : C ≤ 2^r * X^n) :
    C * (r+s-i).choose k * (u-r+i-1).choose i ≤ 2^(r+s+u) * X^n := by
  calc
    _ ≤ 2^r * X^n * 2^(r+s-i) * 2^(u-r+i-1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.choose_le_two_pow _ _)) (Nat.choose_le_two_pow _ _)
    _ = 2^(r+(r+s-i)+(u-r+i-1)) * X^n := by rw [pow_add,pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem sum_bound19 {f : ℕ → ℤ} (hu : 2*(r+s) ≤ u) (hn : n ≤ r+s)
    (hf : ∀ i ≤ n, f i ≤ (2:ℤ)^(r+s+u)*(X:ℤ)^n) :
    ∑ i ∈ Finset.range (n+1), f i ≤ (2:ℤ)^(2*u)*(X:ℤ)^n := by
  have hn' : ((n+1:ℕ):ℤ) ≤ (2:ℤ)^n := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=n)))
  calc
    _ ≤ (Finset.range (n+1)).card • ((2:ℤ)^(r+s+u)*(X:ℤ)^n) :=
      Finset.sum_le_card_nsmul _ _ _ (fun i hi => hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ ≤ (2:ℤ)^n * (2^(r+s+u)*(X:ℤ)^n) := by
      rw [Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn' (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) (by omega)) (by positivity)

private theorem upperA19 (hu : 2*(r+s) ≤ u) (hr : r < u) (hX : 0 < X) :
    -pa19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^s := by
  unfold pa19
  rw [← Finset.sum_neg_distrib]
  apply sum_bound19 hu (by omega)
  intro i hi
  have hc : X^i ≤ 2^r * X^s :=
    (Nat.pow_le_pow_right hX hi).trans (Nat.le_mul_of_pos_left _ (by positivity))
  apply (neg_le_abs _).trans
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg (Int.natCast_nonneg X),
    abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast coeff_bound19 (k:=r) (i:=i) hr (by omega) hc

private theorem upperB19 (hu : 2*(r+s) ≤ u) (hr : r < u) (hX : 0 < X) :
    pb19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^r := by
  unfold pb19
  apply sum_bound19 hu (by omega)
  intro i hi
  have hc : X^i * (1+X)^(r-i) ≤ 2^r * X^r := by
    calc
      _ ≤ X^i * (2*X)^(r-i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2^(r-i) * X^r := by rw [mul_pow,Nat.mul_left_comm,← pow_add,Nat.add_sub_of_le hi]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast coeff_bound19 (k:=s) (i:=i) hr (by omega) hc

/-- The coefficient estimates need only the linear lower bound `r+s < X`. -/
private theorem coef19_general (hu : 2*(r+s) ≤ u) (hs : Odd s) (hX : r+s < X) :
    pa19 X u r s < 0 ∧ -pa19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^s ∧
    0 < pb19 X u r s ∧ pb19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^r := by
  have hr : r < u := by obtain ⟨k,hk⟩ := hs; omega
  have hp : 0 < X := by omega
  exact ⟨negA19 hr hs hX,upperA19 hu hr hp,posB19 hr hp,upperB19 hu hr hp⟩

/-- All four inequalities in `Pade19`. -/
private theorem coef19 (_hu : 15 ≤ u) (he : u = 2*(r+s)+1) (hs : Odd s) (hX : u^2 < X) :
    pa19 X u r s < 0 ∧ -pa19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^s ∧
    0 < pb19 X u r s ∧ pb19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^r := by
  have := Nat.le_self_pow (by decide : 2 ≠ 0) u
  exact coef19_general (by omega) hs (by omega)
end

/- Adapted from PadeGeneral19.lean. -/
section
/-- La estimación de Padé es válida con estos parámetros más generales. -/
private theorem pade19_general {X u r s : ℕ} (hu : 2*(r+s) ≤ u) (hs : Odd s) (hX : r+s < X) :
    (X:ℤ)^(r+s+1) ∣ pa19 X u r s * (1+(X:ℤ))^u - pb19 X u r s ∧
    pa19 X u r s < 0 ∧ -pa19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^s ∧
    0 < pb19 X u r s ∧ pb19 X u r s ≤ (2:ℤ)^(2*u)*(X:ℤ)^r := by
  refine ⟨identidad19_lt ?_, coef19_general hu hs hX⟩
  obtain ⟨j,hj⟩ := hs
  omega

private theorem pade19_completo : Pade19 := by
  intro X u r s _ he hs hX
  have := Nat.le_self_pow (by decide : 2 ≠ 0) u
  exact pade19_general (by omega) hs (by omega)
end

/- Adapted from Cota19.lean. Replace the former condition Q³ ≤ p^(bu)
with Q⁵ ≤ p^(bu). The extra slack in the numerator estimate reduces
the lower cutoff on odd u from 256 to 15. -/
section
open Real

variable {p q a b c d t u r s X Q : ℕ}

/-- Choose the largest odd s with 108s ≤ 43u−45. This allows all odd u ≥ 15. -/
private theorem grados19 (hu : 15 ≤ u) (ho : Odd u) :
    ∃ r s : ℕ, u = 2*(r+s)+1 ∧ Odd s ∧
      u+54*s ≤ 45*(r+s) ∧ 10*u+54*r ≤ 45*(r+s) := by
  let s := 2*((43*u-153)/216)+1
  refine ⟨(u-1)/2-s,s,?_,⟨(43*u-153)/216,rfl⟩,?_,?_⟩ <;>
    have h := Nat.odd_iff.mp ho <;> unfold s <;> omega

private theorem cotas19 (hp : 40000 ≤ p) (hb : 6 ≤ b)
    (hx : X^5 ≤ p^(6*b)) (hq : Q^5 ≤ p^(b*u))
    (hs : u+54*s ≤ 45*(r+s)) (hr : 10*u+54*r ≤ 45*(r+s)) :
    2^(2*u)*X^s ≤ p^(b*(r+s)) ∧ Q*(2^(2*u)*X^r) ≤ p^(b*(r+s)) := by
  have hp0 : 0 < p := by omega
  have h2 : (2^(2*u))^45 ≤ p^(b*u) := by
    calc
      _ = (2^15)^(6*u) := by rw [←pow_mul,←pow_mul]; congr 1; omega
      _ ≤ p^(6*u) := Nat.pow_le_pow_left (by omega : 2^15 ≤ p) _
      _ ≤ _ := Nat.pow_le_pow_right hp0 (Nat.mul_le_mul_right u hb)
  have hX (k : ℕ) : (X^k)^45 ≤ p^(b*(54*k)) := by
    calc
      _ = (X^5)^(9*k) := by rw [←pow_mul,←pow_mul]; congr 1; omega
      _ ≤ (p^(6*b))^(9*k) := Nat.pow_le_pow_left hx _
      _ = _ := by rw [←pow_mul]; congr 1; ring
  have hQ : Q^45 ≤ p^(b*(9*u)) := by
    calc
      _ = (Q^5)^9 := pow_mul Q 5 9
      _ ≤ (p^(b*u))^9 := Nat.pow_le_pow_left hq _
      _ = _ := by rw [←pow_mul]; congr 1; ring
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 45 ≠ 0)).mp
    rw [mul_pow]
    calc
      _ ≤ p^(b*u)*p^(b*(54*s)) := Nat.mul_le_mul h2 (hX s)
      _ = p^(b*(u+54*s)) := by rw [←pow_add,mul_add]
      _ ≤ p^(b*(45*(r+s))) := Nat.pow_le_pow_right hp0 (Nat.mul_le_mul_left b hs)
      _ = _ := by rw [←pow_mul]; congr 1; ring
  · apply (Nat.pow_le_pow_iff_left (by decide : 45 ≠ 0)).mp
    rw [mul_pow,mul_pow]
    calc
      _ ≤ p^(b*(9*u))*(p^(b*u)*p^(b*(54*r))) := Nat.mul_le_mul hQ (Nat.mul_le_mul h2 (hX r))
      _ = p^(b*(10*u+54*r)) := by rw [←pow_add,←pow_add]; congr 1; ring
      _ ≤ p^(b*(45*(r+s))) := Nat.pow_le_pow_right hp0 (Nat.mul_le_mul_left b hr)
      _ = _ := by rw [←pow_mul]; congr 1; ring

private theorem contrad19 (pade : Pade19) (hu : 15 ≤ u)
    (he : u = 2*(r+s)+1) (ho : Odd s) (hX : u^2 < X)
    (hdiv : p^b ∣ X) (hQ : 0 < Q) (hbig : 2 < p^b)
    (hEq : Q*(1+X)^u = 2^c*p^d+1) (hd : b*(r+s+1) ≤ d)
    (ha : 2^(2*u)*X^s ≤ p^(b*(r+s))) (hb : Q*(2^(2*u)*X^r) ≤ p^(b*(r+s))) :
    False := by
  obtain ⟨hpad,hneg,hA,hpos,hB⟩ := pade hu he ho hX
  let A := pa19 X u r s
  let B := pb19 X u r s
  let D := p^(b*(r+s+1))
  have hdiv1 : D ∣ X^(r+s+1) := by
    unfold D
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hdiv _
  have hdiv2 : D ∣ 2^c*p^d := dvd_mul_of_dvd_right (pow_dvd_pow p hd) _
  have h1 : (D:ℤ) ∣ A * (1+(X:ℤ))^u - B :=
    dvd_trans (by exact_mod_cast hdiv1 : (D:ℤ) ∣ (X:ℤ)^(r+s+1)) hpad
  have h2 : (D:ℤ) ∣ (Q:ℤ)*(1+(X:ℤ))^u - 1 := by
    have h : (Q:ℤ)*(1+(X:ℤ))^u = 2^c*(p:ℤ)^d+1 := by exact_mod_cast hEq
    rw [h,add_sub_cancel_right]
    exact_mod_cast hdiv2
  have h3 : (D:ℤ) ∣ (Q:ℤ)*B - A := by
    have heq : (Q:ℤ)*B - A =
        A*((Q:ℤ)*(1+(X:ℤ))^u - 1) - (Q:ℤ)*(A*(1+(X:ℤ))^u - B) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right h2 A) (dvd_mul_of_dvd_right h1 _)
  have hq : (0:ℤ) < Q := by exact_mod_cast hQ
  have h4 : 0 < (Q:ℤ)*B - A := sub_pos.mpr (lt_trans hneg (mul_pos hq hpos))
  have h5 : -A ≤ (p:ℤ)^(b*(r+s)) := hA.trans (by exact_mod_cast ha)
  have h6 : (Q:ℤ)*B ≤ (p:ℤ)^(b*(r+s)) :=
    (mul_le_mul_of_nonneg_left hB hq.le).trans (by exact_mod_cast hb)
  have h7 : 2*(p:ℤ)^(b*(r+s)) < D := by
    have hb' : (2:ℤ) < (p:ℤ)^b := by exact_mod_cast hbig
    have hp0 : 0 < p := Nat.pos_of_ne_zero (by
      intro h
      by_cases h0 : b = 0 <;> simp [h,h0] at hbig)
    unfold D
    push_cast
    rw [Nat.mul_add b (r+s) 1,Nat.mul_one,pow_add,mul_comm]
    exact mul_lt_mul_of_pos_left hb' (by positivity)
  linarith only [Int.le_of_dvd h4 h3,h5,h6,h7]

private theorem potencia19 (hp : 40000 ≤ p) (hb : 6 ≤ b) (ha : 2^a < 8*p) :
    (2^a*p^b)^5 ≤ p^(6*b) := by
  have hp0 : 0 < p := by omega
  have h8 : 8^5 ≤ p := by omega
  calc
    _ ≤ ((8*p)*p^b)^5 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ha.le) _
    _ = 8^5*p^5*(p^b)^5 := by rw [mul_pow,mul_pow]
    _ ≤ p*p^5*(p^b)^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8)
    _ = p^6*(p^b)^5 := by rw [pow_succ' p 5]
    _ ≤ p^b*(p^b)^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp0 hb)
    _ = p^(6*b) := by rw [mul_comm 6 b,pow_mul,pow_succ' (p^b) 5]

private theorem profundidad19 (hp : 1 < p) (hc : 3 ≤ c)
    (hQ : p^b < Q) (hx : p^b ≤ X) (hEq : Q*(1+X)^u = 2^c*p^d+1)
    (h2 : (2^c)^2 ≤ 2^c*p^d+1) (he : u = 2*(r+s)+1) :
    b*(r+s+1) ≤ d := by
  have hc' : 1 < (2:ℕ)^c := Nat.one_lt_pow (by omega) (by decide)
  have hl : 2^c ≤ p^d := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2^c) (show p^d+1 ≤ 2^c by omega)
    rw [mul_add,mul_one,←sq] at hh
    omega
  have hcmp : p^(b*(u+1)) < Q*(1+X)^u := by
    rw [pow_mul,pow_succ']
    exact Nat.mul_lt_mul_of_lt_of_le hQ (Nat.pow_le_pow_left (by omega) _)
      (by positivity)
  rw [hEq] at hcmp
  have hfin : p^(b*(u+1)) ≤ p^(d*2) := by
    rw [pow_mul p d 2,sq]
    exact (Nat.le_of_lt_succ hcmp).trans (Nat.mul_le_mul_right _ hl)
  have h := (Nat.pow_le_pow_iff_right hp).mp hfin
  rw [show u+1 = (r+s+1)*2 by omega,←mul_assoc] at h
  omega

private theorem fiveGap89 (hp : 1 < p) (h : 5*((t:ℝ)*log 3/log p) ≤ (u:ℝ)*b) :
    (3^(t-u))^5 ≤ p^(b*u) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 := zero_lt_one.trans hp'
  have hP := log_pos hp'
  rw [←mul_div_assoc,div_le_iff₀ hP] at h
  have hh : ((3:ℝ)^t)^5 ≤ (p:ℝ)^(b*u) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow,log_pow]
    push_cast
    linarith only [h]
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.sub_le t u)) 5).trans (by exact_mod_cast hh)

set_option maxHeartbeats 800000 in
theorem dirGap89 (hstrip : 40000 ≤ p ∧ t < 2*p)
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b < d) (hac : a ≤ c) (hu : 15 ≤ u) (h2 : (2^c)^2 ≤ 3^t*q^u) :
    (u:ℝ)*b < 5*((t:ℝ)*log 3/log p) := by
  by_contra! h
  obtain ⟨hp,htp⟩ := hstrip
  obtain ⟨hp0,hq,h5,h11,ha3,hc3,h6b,hb0,hd0,hr0,hu3,ho0,ht0,hx0,hy0⟩ := H
  have h6 := Nat.le_of_dvd hb0 h6b
  have hd := hbd
  have hc := ha3.trans hac
  have htu := ht0
  have ht : 0 < t := by omega
  obtain ⟨hr,_,_,_,_,_,_,_,_,_,_,_,_,hm⟩ :=
    algebraic_reduction hp0 hq h5 h11 ha3 hc h6b hb0 (by omega)
      hr0 ht hu3 ho0 hx0 hy0
  obtain ⟨_,_,_,_,_,_,_,_,hdiv,_⟩ :=
    positive_core hp0 hq h5 h11 ha3 hc h6b hb0 (by omega)
      hr0 hu3 ho0 htu hx0 hy0
  rw [show t-u+(u-t) = t-u by omega,min_eq_left hd.le] at hm
  rw [min_eq_left hac] at hdiv
  have ha : 2^a < 8*p := by
    have hh := Nat.le_of_dvd (show 0 < t-u by omega) hdiv
    have ha := ha3
    have he : 2^a = 2^(a-2)*4 := by
      rw [show (4:ℕ)=2^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ a)]
    omega
  have hx := hx0
  rw [hr,pow_one] at hx
  let X := 2^a*p^b
  let Q := 3^(t-u)
  have hEq : Q*(1+X)^u = 2^c*p^d+1 := by
    unfold Q X
    rw [add_comm 1,hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u ≤ t),hy0]
  have hX : p^b ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  have hQ : p^b < Q := hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hX' : u^2 < X := (Nat.pow_lt_pow_left (by omega : u < p) (by decide : 2 ≠ 0)).trans_le
    ((Nat.pow_le_pow_right hp0.pos (by omega : 2 ≤ b)).trans hX)
  have hbig : 2 < p^b := (show 2 < p by omega).trans_le
    (by simpa using Nat.pow_le_pow_right hp0.pos (by omega : 1 ≤ b))
  obtain ⟨i,j,he,ho,hs,hr'⟩ := grados19 hu ho0
  obtain ⟨hA,hB⟩ := cotas19 hp h6 (potencia19 hp h6 ha) (fiveGap89 hp0.one_lt h) hs hr'
  rw [←hy0] at h2
  have hD := profundidad19 hp0.one_lt hc hQ hX hEq h2 he
  exact contrad19 pade19_completo hu he ho hX' (dvd_mul_left _ _) (by unfold Q; positivity)
    hbig hEq hD hA hB
end

end Stage89
#print axioms Stage89.dirGap89
