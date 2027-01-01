import Convex103

/-! Three simultaneous constraints on the fractions in lowest terms, and
a single bound for the product of all six reduced factors. -/
namespace Stage103
set_option maxHeartbeats 1500000

def num103 (x y r s i : ℕ) : ℕ :=
  (y+i)^r / Nat.gcd ((y+i)^r) ((x+i)^s)

def den103 (x y r s i : ℕ) : ℕ :=
  (x+i)^s / Nat.gcd ((y+i)^r) ((x+i)^s)

theorem reduction103 {x y : ℕ} (hy : 0<y) (r s i : ℕ) :
    0<num103 x y r s i ∧
    (x+i)^s*num103 x y r s i = (y+i)^r*den103 x y r s i := by
  have hp : 0<(y+i)^r := by positivity
  have hg := Nat.gcd_pos_of_pos_left ((x+i)^s) hp
  unfold num103 den103
  refine ⟨Nat.div_pos (Nat.gcd_le_left _ hp) hg,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  rw [mul_assoc,mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),mul_comm]

/-- Every pair of triples, with no restriction on prime support, obeys
the curvature and convexity bounds after exact gcd cancellation. -/
theorem mixed103 {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r≤s) :
    let A := num103 x y r s
    let B := den103 x y r s
    (x+1)^2 < s*(A 0*(B 1)^2*A 2) ∧
    (x+1)^2 < (s*(s+1))*(A 0*B 1*B 2) ∧
    (r<s → (x+2)^2 < s^2*(A 0*A 1*B 2)) := by
  have hh := reduction103 (x:=x) (hx.trans hxy) r s
  exact ⟨curvature103 hx hxy hr hrs (fun i _ => (hh i).1) (fun i _ => (hh i).2),
    convex103 hx hxy hr hrs (fun i _ => (hh i).1) (fun i _ => (hh i).2)⟩

private theorem centreProduct103 {K P Q T U : ℕ} (hp : 0<P) (hq : 0<Q)
    (he : T*Q=U*P) (ht : K<T) (hu : Q<P → K<U) :
    K^2 * max P Q < T*U * min P Q := by
  rcases le_or_gt P Q with h|h
  · rw [max_eq_right h,min_eq_left h,mul_assoc T,←he,←mul_assoc,←sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left ht (by decide)) hq
  rw [max_eq_left h.le,min_eq_right h.le,mul_comm T U,mul_assoc U,he,←mul_assoc,←sq]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (hu h) (by decide)) hp

/-- A symmetric estimate for the total product. The ratio max/min
retains the gain from the mismatch between the central powers. -/
theorem mixedProduct103 {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r≤s) :
    let A := num103 x y r s
    let B := den103 x y r s
    let N := A 0*A 1*A 2
    let D := B 0*B 1*B 2
    (x+1)^4 * x^s * (y+2)^r * max ((x+1)^s) ((y+1)^r) <
      (s*(s+1))^2 * (N*D) * (x+2)^s * y^r * min ((x+1)^s) ((y+1)^r) := by
  let A := num103 x y r s
  let B := den103 x y r s
  let N := A 0*A 1*A 2
  let D := B 0*B 1*B 2
  let C := s*(s+1)
  let T := C*(A 0*B 1*B 2)
  let U := C*(A 0*A 1*B 2)
  have he (i : ℕ) : (x+i)^s*A i=(y+i)^r*B i := (reduction103 (hx.trans hxy) r s i).2
  have hc : T*(y+1)^r=U*(x+1)^s := by
    calc
      _ = C*A 0*B 2*((y+1)^r*B 1) := by unfold T; ring
      _ = _ := by rw [←he 1]; unfold U; ring
  obtain ⟨_,ht,hu⟩ := mixed103 hx hxy hr hrs
  have hu' (h : (y+1)^r < (x+1)^s) : (x+1)^2<U := by
    have hrs' : r<s := lt_of_le_of_ne hrs (by
      rintro rfl
      exact not_lt_of_ge (Nat.pow_le_pow_left (by omega : x+1≤y+1) _) h)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : x+1≤x+2) _)
      ((hu hrs').trans_le (Nat.mul_le_mul_right _ (by unfold C; nlinarith : s^2≤C)))
  have hb := centreProduct103 (by positivity) (by positivity) hc ht hu'
  have he₀ : x^s*A 0=y^r*B 0 := he 0
  have hj : T*U*(x^s*(y+2)^r) = C^2*(N*D)*(x+2)^s*y^r := by
    calc
      _ = C^2*(A 0*A 1*B 1*B 2)*(x^s*A 0)*((y+2)^r*B 2) := by unfold T U; ring
      _ = _ := by rw [he₀,←he 2]; unfold N D; ring
  dsimp only
  calc
    _ = ((x+1)^2)^2 * max ((x+1)^s) ((y+1)^r) * (x^s*(y+2)^r) := by ring
    _ < T*U * min ((x+1)^s) ((y+1)^r) * (x^s*(y+2)^r) :=
      Nat.mul_lt_mul_of_pos_right hb (by positivity)
    _ = _ := by rw [mul_right_comm _ (min _ _),hj]

private theorem doubleEndpoint103 {x s : ℕ} (h : 4*s≤x+2) :
    (x+2)^s ≤ 2*x^s := by
  have hb (j : ℕ) : (x+2)^j*(x+2) ≤ x^j*(x+2) + 2*j*(x+2)^j := by
    induction j with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ (x^k*(x+2)+2*k*(x+2)^k)*(x+2) := by
          rw [pow_succ]
          exact Nat.mul_le_mul_right _ ih
        _ = x^(k+1)*(x+2)+2*k*(x+2)^(k+1)+2*x^k*(x+2) := by ring
        _ ≤ x^(k+1)*(x+2)+2*k*(x+2)^(k+1)+2*(x+2)^k*(x+2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))) _
        _ = _ := by ring
  have hc : 2*(2*s*(x+2)^s)≤(x+2)^s*(x+2) := by
    rw [←mul_assoc,←mul_assoc,show 2*2=4 by decide,mul_comm (4*s)]
    exact Nat.mul_le_mul_left _ h
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<x+2)
  rw [mul_assoc 2]
  have := hb s
  omega

/-- For a short exponent the endpoint correction costs at most a factor
of two, independently of y. -/
theorem mixedShort103 {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r≤s) (h : 4*s≤x+2) :
    let A := num103 x y r s
    let B := den103 x y r s
    let N := A 0*A 1*A 2
    let D := B 0*B 1*B 2
    (x+1)^4 * max ((x+1)^s) ((y+1)^r) <
      2 * (s*(s+1))^2 * (N*D) * min ((x+1)^s) ((y+1)^r) := by
  have hb := mixedProduct103 hx hxy hr hrs
  dsimp only at hb ⊢
  apply Nat.lt_of_mul_lt_mul_right (a:=x^s*(y+2)^r)
  have hc := Nat.mul_le_mul (doubleEndpoint103 h) (Nat.pow_le_pow_left (by omega : y≤y+2) r)
  calc
    _ = (x+1)^4 * x^s * (y+2)^r * max ((x+1)^s) ((y+1)^r) := by ring
    _ < _ := hb
    _ ≤ _ := by
      rw [mul_assoc _ ((x+2)^s) (y^r)]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)).trans (le_of_eq (by ring))

end Stage103
