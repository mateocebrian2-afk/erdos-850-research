import GrowthForm90
namespace Stage93

set_option maxHeartbeats 1500000
abbrev Row := List ℤ
abbrev Grid := List Row

def rowVal (x : ℤ) : Row → ℤ
  | [] => 0
  | a::r => a+x*rowVal x r

def gridVal (x y : ℤ) : Grid → ℤ
  | [] => 0
  | a::r => rowVal x a+y*gridVal x y r

def plusR : Row → Row → Row
  | [], t => t
  | r, [] => r
  | a::r,b::t => (a+b)::plusR r t

def plusG : Grid → Grid → Grid
  | [], t => t
  | r, [] => r
  | a::r,b::t => plusR a b::plusG r t

private theorem plusR_eval (x : ℤ) (r t : Row) :
    rowVal x (plusR r t) = rowVal x r + rowVal x t := by
  induction r generalizing t with
  | nil => simp [plusR,rowVal]
  | cons a r ih =>
    cases t with
    | nil => simp [plusR,rowVal]
    | cons b t => rw [plusR,rowVal,rowVal,rowVal,ih]; ring

private theorem plusG_eval (x y : ℤ) (r t : Grid) :
    gridVal x y (plusG r t) = gridVal x y r + gridVal x y t := by
  induction r generalizing t with
  | nil => simp [plusG,gridVal]
  | cons a r ih =>
    cases t with
    | nil => simp [plusG,gridVal]
    | cons b t => rw [plusG,gridVal,gridVal,gridVal,plusR_eval,ih]; ring

inductive Expr93 where
  | mon : ℤ → ℕ → ℕ → Expr93
  | add : Expr93 → Expr93 → Expr93

def Expr93.value (x y : ℤ) : Expr93 → ℤ
  | .mon c i j => c*x^i*y^j
  | .add p q => value x y p + value x y q

def Expr93.grid : Expr93 → Grid
  | .mon c i j => List.replicate j [] ++ [List.replicate i 0 ++ [c]]
  | .add p q => plusG p.grid q.grid

private theorem repR (x c : ℤ) (i : ℕ) :
    rowVal x (List.replicate i 0 ++ [c]) = c*x^i := by
  induction i with
  | zero => simp [rowVal]
  | succ i ih => rw [List.replicate_succ,List.cons_append,rowVal,ih,pow_succ]; ring

private theorem repG (x y : ℤ) (r : Row) (j : ℕ) :
    gridVal x y (List.replicate j [] ++ [r]) = rowVal x r*y^j := by
  induction j with
  | zero => simp [gridVal]
  | succ j ih => rw [List.replicate_succ,List.cons_append,gridVal,rowVal,ih,pow_succ]; ring

private theorem expr_eval (x y : ℤ) (p : Expr93) :
    gridVal x y p.grid = p.value x y := by
  induction p with
  | mon c i j => rw [Expr93.grid,repG,repR,Expr93.value]
  | add p q hp hq => rw [Expr93.grid,plusG_eval,hp,hq,Expr93.value]

def scaleR (c : ℤ) (r : Row) := r.map (fun a => c*a)

private theorem scaleR_eval (x c : ℤ) (r : Row) :
    rowVal x (scaleR c r) = c*rowVal x r := by
  induction r with
  | nil => simp [rowVal,scaleR]
  | cons a r ih =>
    change c*a+x*rowVal x (scaleR c r)=c*(a+x*rowVal x r)
    rw [ih]; ring

private theorem scaleG_eval (x y c : ℤ) (r : Grid) :
    gridVal x y (r.map (scaleR c)) = c*gridVal x y r := by
  induction r with
  | nil => simp [gridVal]
  | cons a r ih =>
    rw [List.map_cons,gridVal,scaleR_eval,ih,gridVal]; ring

/-- Horner translation in the first variable. -/
def shiftR (c : ℤ) : Row → Row
  | [] => []
  | a::r =>
    let t := shiftR c r
    plusR (a::t) (scaleR c t)

/-- Simultaneous translation by c at both coordinates. -/
def shiftG (c : ℤ) : Grid → Grid
  | [] => []
  | a::r =>
    let t := shiftG c r
    plusG (shiftR c a::t) (t.map (scaleR c))

private theorem shiftR_eval (x c : ℤ) (r : Row) :
    rowVal x (shiftR c r) = rowVal (x+c) r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [shiftR,plusR_eval,scaleR_eval,rowVal,ih]; ring

private theorem shiftG_eval (x y c : ℤ) (r : Grid) :
    gridVal x y (shiftG c r) = gridVal (x+c) (y+c) r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [shiftG,plusG_eval,scaleG_eval,gridVal,ih,shiftR_eval]; ring

def zeroPrefix : ℕ → Row → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, a::r => a == 0 && zeroPrefix n r

def slots : ℕ → Grid → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, a::r => zeroPrefix ((16*(n+1)+2)/3) a && slots n r

def clears (p : Expr93) (n : ℕ) (c : ℤ) := slots n (shiftG c p.grid)

private theorem row_dvd (x : ℤ) (i : ℕ) (r : Row)
    (h : zeroPrefix i r = true) : x^i ∣ rowVal x r := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    cases r with
    | nil => exact dvd_zero _
    | cons a r =>
      simp only [zeroPrefix,Bool.and_eq_true,beq_iff_eq] at h
      rw [rowVal,h.1,zero_add,pow_succ']
      exact mul_dvd_mul (dvd_refl x) (ih r h.2)

private theorem grid_dvd (x y : ℤ)
    (H : ∀ n : ℕ, y^n ∣ x^((16*n+2)/3))
    (n : ℕ) (r : Grid) (h : slots n r = true) :
    y^n ∣ gridVal x y r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    cases r with
    | nil => exact dvd_zero _
    | cons a r =>
      simp only [slots,Bool.and_eq_true] at h
      rw [gridVal]
      refine dvd_add ((H _).trans (row_dvd x _ a h.1)) ?_
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl y) (ih r h.2)

/-- A finite certificate on integer coefficients suffices at every height. -/
theorem taylor93 (p : Expr93) (n : ℕ) (c : ℤ) (ok : clears p n c = true)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ q : ℕ, q.Prime → 3*y.factorization q ≤ 16*x.factorization q) :
    (y:ℤ)^n ∣ p.value ((x:ℤ)+c) ((y:ℤ)+c) := by
  have hd (m : ℕ) : (y:ℤ)^m ∣ (x:ℤ)^((16*m+2)/3) := by
    have d : y^m ∣ x^((16*m+2)/3) := by
      apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
      rw [Nat.factorization_pow,Nat.factorization_pow]
      intro q
      simp only [Finsupp.smul_apply,smul_eq_mul]
      by_cases hq : q.Prime
      · have hb : 16*m ≤ 3*((16*m+2)/3) := by omega
        linarith only [Nat.mul_le_mul_right m (H q hq),
          Nat.mul_le_mul_right (x.factorization q) hb]
      rw [Nat.factorization_eq_zero_of_not_prime y hq]; simp
    exact_mod_cast d
  rw [←expr_eval,←shiftG_eval]
  exact grid_dvd _ _ hd n _ ok

end Stage93
#print axioms Stage93.taylor93
