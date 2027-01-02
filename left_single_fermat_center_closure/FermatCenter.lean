import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace LeftFermatCenter

-- The two available odd primes cover exact primitive orders of all
-- nontrivial divisors of j (base t has no Zsigmondy exception).
theorem j_eq_two (j A B:ℕ) (hj:j%4=2)
    (hcover:∀ d:ℕ,1<d → d∣j → d=A ∨ d=B) : j=2 := by
  let m:=j/2
  have hmj:j=2*m := by dsimp[m]; omega
  by_contra hn
  have hm:1<m := by omega
  have hmne:m≠2 := by omega
  have h2:2∣j := ⟨m,hmj⟩
  have hmd:m∣j := ⟨2,by rw[hmj,Nat.mul_comm]⟩
  have hjm:m<j := by omega
  have hj2:2<j := by omega
  have hA:=hcover 2 (by decide) h2
  have hB:=hcover m hm hmd
  have hC:=hcover j (by omega) (dvd_refl j)
  rcases hA with hA|hA <;>
    rcases hB with hB|hB <;>
    rcases hC with hC|hC <;> omega

-- t+1=2*3^h with t=1 mod8 and t nonresidue mod5.
theorem h_mod4 (h:Fin 4)
    (h8:(2*3^h.val+7)%8=1)
    (h5:((2*3^h.val+4)%5=2 ∨ (2*3^h.val+4)%5=3)) :
    h.val=2 := by
  fin_cases h <;> norm_num at *

theorem t17_exception :
    (2*3^2-1:ℕ)=17 ∧ 17-1=16 ∧ 17+1=2*3^2 := by decide

-- Odd part n=a−1. If 3 divides n, the only non-3 divisor >1
-- allowed by the single primitive prime C is one unique order.
theorem n_even_k_budget (n A:ℕ) (hn:0<n) (h3:3∣n)
    (hcover:∀ d:ℕ,1<d → d∣n → d≠3 → d=A) :
    n=3 ∨ n=9 := by
  obtain ⟨m,hm⟩:=h3
  by_cases h1:m=1
  · left
    omega
  by_cases h2:m=3
  · right
    omega
  have hmp:1<m := by omega
  have hnm:m<n := by omega
  have hn3:n≠3 := by omega
  have hmd:m∣n := ⟨3,by rw[hm,Nat.mul_comm]⟩
  have hmA:=hcover m hmp hmd h2
  have hnA:=hcover n (by omega) (dvd_refl n) hn3
  omega

theorem no_power2_ten (k:ℕ) : 2^k≠10 := by
  cases k with
  | zero => decide
  | succ k =>
    rw[pow_succ]
    intro h
    have h5:2^k=5 := by omega
    cases k with
    | zero => norm_num at h5
    | succ k =>
      rw[pow_succ] at h5
      omega

-- Powers of two modulo3 for arbitrary exponent.
theorem pow2_mod3_pair (k:ℕ) :
    2^(2*k)%3=1 ∧ 2^(2*k+1)%3=2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hA : (2:ℕ)^(2*(k+1))=2^(2*k)*4 := by
      rw[show 2*(k+1)=2*k+2 by omega,pow_add]
      norm_num
    have ha : (2:ℕ)^(2*(k+1))%3=1 := by
      rw[hA,Nat.mul_mod,ih.1]
    constructor
    · exact ha
    · rw[pow_succ,Nat.mul_mod,ha]

theorem pow2_mod3_odd (k:ℕ) (hk:k%2=1) :
    2^k%3=2 := by
  have h:k=2*(k/2)+1 := by omega
  rw[h]
  exact (pow2_mod3_pair (k/2)).2

theorem pow2_mod3_even (k:ℕ) (hk:k%2=0) :
    2^k%3=1 := by
  have h:k=2*(k/2) := by omega
  rw[h]
  exact (pow2_mod3_pair (k/2)).1

theorem pow8_mod7 (k:ℕ) : 8^k%7=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw[pow_succ,Nat.mul_mod,ih]

theorem pow2_mod7_two (a:ℕ) (ha:a%3=2) :
    2^a%7=4 := by
  have h:a=3*(a/3)+2 := by omega
  calc
    2^a%7 = (2^(3*(a/3)+2):ℕ)%7 := congrArg (fun z:ℕ => 2^z%7) h
    _ = (8^(a/3)*4)%7 := by rw[pow_add,pow_mul]; norm_num
    _ = 4 := by rw[Nat.mul_mod,pow8_mod7]

theorem fermat_odd_r7 : ∀ t R r : Fin 7,
    t.val=5 →
    t.val^2%7=(2*R.val+1)%7 →
    (2*R.val^2+6)%7=r.val → r.val=0 := by decide

theorem fermat_odd_exponent_residue (k:ℕ) (hk:k%2=1) :
    ((2:ℕ)^(2^k)+1)%7=5 := by
  have ha:=pow2_mod3_odd k hk
  have hp:=pow2_mod7_two (2^k) ha
  rw[Nat.add_mod,hp]

#print axioms j_eq_two
#print axioms h_mod4
#print axioms t17_exception
#print axioms n_even_k_budget
#print axioms no_power2_ten
#print axioms pow2_mod3_pair
#print axioms pow2_mod3_odd
#print axioms pow2_mod3_even
#print axioms pow8_mod7
#print axioms pow2_mod7_two
#print axioms fermat_odd_r7
#print axioms fermat_odd_exponent_residue

end LeftFermatCenter
