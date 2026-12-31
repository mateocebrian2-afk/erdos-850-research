import Fast34
namespace Cubic850.N35
open Finset
open Cubic850.Momentos26.Cert11 (chebPair chebQ)
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Fixed point scale. All recurrence arithmetic is in the integers. -/
def S : ℤ := 10^40
theorem Spos : 0 < (S:ℚ) := by norm_num [S]

/-- Euclidean division introduces strictly less than one unit of error. -/
theorem div_error (a b : ℤ) (hb : 0 < b) :
    |((a/b:ℤ):ℚ)-(a:ℚ)/(b:ℚ)| ≤ 1 := by
  have hbq : 0 < (b:ℚ) := by exact_mod_cast hb
  have h0 : (0:ℚ) ≤ (a%b:ℤ) := by exact_mod_cast Int.emod_nonneg a (ne_of_gt hb)
  have h1 : ((a%b:ℤ):ℚ) < b := by exact_mod_cast Int.emod_lt_of_pos a hb
  have hE : (((a/b:ℤ):ℚ)*(b:ℚ))+((a%b:ℤ):ℚ) = (a:ℚ) := by
    exact_mod_cast Int.ediv_mul_add_emod a b
  rw [abs_le]
  constructor
  · have H : (a:ℚ)/(b:ℚ) ≤ ((a/b:ℤ):ℚ)+1 := (div_le_iff₀ hbq).mpr (by linarith)
    linarith
  · have H : ((a/b:ℤ):ℚ) ≤ (a:ℚ)/(b:ℚ) := (le_div_iff₀ hbq).mpr (by linarith)
    linarith

def step (a b : ℤ) (p : ℤ×ℤ) : ℤ×ℤ := (p.2,(2*a*p.2)/b-p.1)
def start (a b : ℤ) : ℤ×ℤ := (S,(S*a)/b)
def pairs (a b : ℤ) (n : ℕ) : ℤ×ℤ := (step a b)^[n] (start a b)

theorem pair_error (a b : ℤ) (hb : 0 < b) (hz : |(a:ℚ)/(b:ℚ)| ≤ 1) (n : ℕ) :
    |((pairs a b n).1:ℚ) - (S:ℚ)*(chebPair ((a:ℚ)/(b:ℚ)) n).1| ≤ (3:ℚ)^n ∧
    |((pairs a b n).2:ℚ) - (S:ℚ)*(chebPair ((a:ℚ)/(b:ℚ)) n).2| ≤ (3:ℚ)^(n+1) := by
  let z : ℚ := (a:ℚ)/(b:ℚ)
  induction n with
  | zero =>
    constructor
    · simp [pairs,start,chebPair]
    · have H := div_error (S*a) b hb
      push_cast at H
      calc
        _ = |((S*a/b:ℤ):ℚ)-(S:ℚ)*z| := by simp [pairs,start,chebPair,z]
        _ ≤ 1 := by convert H using 1 <;> unfold z <;> ring
        _ ≤ _ := by norm_num
  | succ n ih =>
    have hp : pairs a b (n+1) = step a b (pairs a b n) := by
      unfold pairs;rw [Function.iterate_succ_apply']
    rw [hp]
    constructor
    · exact ih.2
    · let c := pairs a b n
      let q := chebPair z n
      have hround := div_error (2*a*c.2) b hb
      push_cast at hround
      have hround' : |((2*a*c.2/b:ℤ):ℚ)-2*z*(c.2:ℚ)| ≤ 1 := by
        convert hround using 1 <;> unfold z <;> ring
      have h1 : |(c.1:ℚ)-(S:ℚ)*q.1| ≤ (3:ℚ)^n := ih.1
      have h2 : |(c.2:ℚ)-(S:ℚ)*q.2| ≤ (3:ℚ)^(n+1) := ih.2
      have hmul : |2*z*((c.2:ℚ)-(S:ℚ)*q.2)| ≤ 2*(3:ℚ)^(n+1) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℚ)≤2)]
        have H := mul_le_mul hz h2 (abs_nonneg _) (by norm_num : (0:ℚ)≤1)
        linarith
      have he : (((step a b c).2:ℤ):ℚ)-(S:ℚ)*(chebPair z (n+1)).2 =
          (((2*a*c.2/b:ℤ):ℚ)-2*z*(c.2:ℚ))+
          (2*z*((c.2:ℚ)-(S:ℚ)*q.2)-((c.1:ℚ)-(S:ℚ)*q.1)) := by
        simp only [step,Int.cast_sub,chebPair]
        change _ = _ 
        unfold q
        ring
      change |(((step a b c).2:ℤ):ℚ)-(S:ℚ)*(chebPair z (n+1)).2| ≤ _
      rw [he]
      have hsub := abs_sub (2*z*((c.2:ℚ)-(S:ℚ)*q.2)) ((c.1:ℚ)-(S:ℚ)*q.1)
      have hadd := abs_add_le (((2*a*c.2/b:ℤ):ℚ)-2*z*(c.2:ℚ))
          (2*z*((c.2:ℚ)-(S:ℚ)*q.2)-((c.1:ℚ)-(S:ℚ)*q.1))
      have h3 : (1:ℚ) ≤ 3^n := one_le_pow₀ (by norm_num)
      rw [show n+1+1=n+2 by omega,pow_succ (3:ℚ) (n+1),pow_succ (3:ℚ) n]
      rw [pow_succ (3:ℚ) n] at hmul
      linarith only [hround',hmul,h1,hsub,hadd,h3]

def approxVec (M : ℕ) (a b : ℤ) : Vector ℤ M :=
  let v := (List.iterate (step a b) (start a b) (M+1)).toArray
  Vector.ofFn (fun d => ((v[d.val+1]?).getD (0,0)).1)

theorem approxVec_get (M : ℕ) (a b : ℤ) (d : Fin M) :
    (approxVec M a b)[d.val] = (pairs a b (d.val+1)).1 := by
  unfold approxVec pairs
  rw [Vector.getElem_ofFn]
  simp only [List.getElem?_toArray]
  rw [List.getElem?_iterate _ _ _ _ (by have := d.isLt;omega)]
  rfl

theorem approxVec_error (M : ℕ) (a b : ℤ) (hb : 0 < b) (hz : |(a:ℚ)/(b:ℚ)| ≤ 1) (d : Fin M) :
    |((approxVec M a b)[d.val]:ℚ)-(S:ℚ)*chebQ (d.val+1) ((a:ℚ)/(b:ℚ))| ≤ (3:ℚ)^M := by
  rw [approxVec_get]
  exact ((pair_error a b hb hz (d.val+1)).1).trans
    (pow_le_pow_right₀ (by norm_num) (by have := d.isLt;omega))

end Cubic850.N35
#print axioms Cubic850.N35.approxVec_error
