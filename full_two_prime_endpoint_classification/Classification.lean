import Mathlib.Tactic
namespace FullTwoPrimeEndpoints850

-- The two modular expansions used in the Mersenne branch, in an arbitrary
-- commutative ring with a square-zero element (e.g. modulo A^2).
theorem nilpotent_binomial {R : Type*} [CommRing R] (x : R) (hx : x*x=0)
    (n : ℕ) : (1+x)^n=1+(n:R)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,ih,Nat.cast_succ]
      calc
        (1+(n:R)*x)*(1+x) = 1+((n:R)+1)*x+(n:R)*(x*x) := by ring
        _ = _ := by rw [hx,mul_zero,add_zero]

theorem nilpotent_inverse {R : Type*} [CommRing R] (x s : R) (hx : x*x=0)
    (hs : (1+x)*s=1) : s=1-x := by
  have hh : (1-x)*(1+x)=1 := by linear_combination -hx
  calc
    s = ((1-x)*(1+x))*s := by rw [hh,one_mul]
    _ = (1-x)*((1+x)*s) := by ring
    _ = 1-x := by rw [hs,mul_one]

-- Once 2h+1 is a positive multiple of A and h<A-1, h is forced.
theorem unique_half (A h : ℕ) (hA : A>1) (hh : h<A-1)
    (hd : A ∣ 2*h+1) : 2*h=A-1 := by
  obtain ⟨k,hk⟩ := hd
  have hkpos : k>0 := by
    by_contra hn
    have hz : k=0 := by omega
    rw [hz,mul_zero] at hk
    omega
  by_cases hk1 : k=1
  · rw [hk1,mul_one] at hk
    omega
  · have hkge : 2≤k := by omega
    have hm : A*2≤A*k := Nat.mul_le_mul_left A hkge
    omega

-- Final nonasymptotic bound, valid for every A>=7 without a height cutoff.
theorem mersenne_size_impossible (A h S : ℕ) (hA : A≥7)
    (hrel : 2*h=A-1) (hS : S=(2*A+1)^h)
    (hlower : A^(A-2)*(A-1)<S) : False := by
  have hc : 6≤A-1 := by omega
  have hm : 6*(A-1)≤(A-1)*(A-1) := Nat.mul_le_mul_right _ hc
  have hb : 2*A+1≤(A-1)^2 := by
    have hlin : 2*A+1≤6*(A-1) := by omega
    exact le_trans hlin (by simpa [pow_two] using hm)
  have hpow : (2*A+1)^h≤((A-1)^2)^h := by gcongr
  rw [←pow_mul,hrel] at hpow
  have hpow2 : (A-1)^(A-1)≤A^(A-2)*(A-1) := by
    calc
      (A-1)^(A-1) = (A-1)^((A-2)+1) := by congr 1 <;> omega
      _ = (A-1)^(A-2)*(A-1) := by rw [pow_succ]
      _ ≤ A^(A-2)*(A-1) := by gcongr <;> omega
  rw [hS] at hlower
  exact (not_lt_of_ge (le_trans hpow hpow2)) hlower

-- The lower estimate for the alternating sum from its exact rational
-- identity; no real logarithm or approximate inequality is used.
theorem alternating_lower (A S : ℕ) (hA : A≥3)
    (hS : (A+1)*S=A^A+1) : A^(A-2)*(A-1)<S := by
  have hp : A^A=A^(A-2)*A^2 := by
    rw [←pow_add]
    congr 1 <;> omega
  have hprod : (A+1)*(A-1)+1=A^2 := by
    have he : A-1+1=A := by omega
    nlinarith
  by_contra hn
  have hs : S≤A^(A-2)*(A-1) := by omega
  have hm := Nat.mul_le_mul_left (A+1) hs
  rw [hS,hp] at hm
  have hx : (A+1)*(A^(A-2)*(A-1))=A^(A-2)*((A+1)*(A-1)) := by ring
  rw [hx] at hm
  have hy : A^(A-2)*((A+1)*(A-1))+A^(A-2)=A^(A-2)*A^2 := by
    calc
      _ = A^(A-2)*((A+1)*(A-1)+1) := by ring
      _ = _ := by rw [hprod]
  omega

-- Concrete primitive orders and exceptional values; the classical
-- primitive-divisor and Ljunggren theorems remain external inputs.
theorem order_3_mod5 :
    (3:ZMod 5)^4=1 ∧ ∀ i : Fin 3, (3:ZMod 5)^(i.val+1)≠1 := by decide
theorem order_3_mod7 :
    (3:ZMod 7)^6=1 ∧ ∀ i : Fin 5, (3:ZMod 7)^(i.val+1)≠1 := by decide
theorem order_3_mod17 :
    (3:ZMod 17)^16=1 ∧ ∀ i : Fin 15, (3:ZMod 17)^(i.val+1)≠1 := by decide
theorem order_5_mod3 :
    (5:ZMod 3)^2=1 ∧ (5:ZMod 3)≠1 := by decide
theorem order_11_mod3 :
    (11:ZMod 3)^2=1 ∧ (11:ZMod 3)≠1 := by decide
theorem fermat_exception :
    (3:ℕ)^8+1=2*17*193 ∧ ¬17∣(193:ℕ) := by decide
theorem ljunggren_exception : (3^5-1:ℕ)=2*11^2 := by decide

def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
 [(3,5,19,1,2,2,1),(3,5,49,4,1,1,2),
  (3,7,13,2,1,1,1),(3,7,55,1,3,3,1),(3,7,97,5,1,1,2),
  (5,3,11,1,1,2,1),(5,3,161,5,1,1,4),
  (11,3,23,1,1,3,1),(11,3,485,2,2,1,5)]

theorem table_factorizations :
    rows.all (fun (A,B,N,a,b,f,g) =>
      (N-1 == 2^a*A^b) && (N+1 == 2^f*B^g)) = true := by decide

def exceptionalPairs : List (ℕ × ℕ) :=
  [(19,49),(13,55),(13,97),(55,97),(11,161),(23,485),(5,17)]

theorem table_coprime :
    exceptionalPairs.all (fun (N,M) => Nat.gcd N M == 1) = true := by decide

theorem pair_gcd (N M : ℕ) (hm : (N,M) ∈ exceptionalPairs) :
    Nat.gcd N M=1 := by
  simp [exceptionalPairs] at hm
  rcases hm with h|h|h|h|h|h|h <;> obtain ⟨hN,hM⟩ := h <;> subst N <;> subst M <;> decide

-- The finite table is enough to exclude a common center prime. The
-- infinite classification in the written proof is explicit here.
theorem no_common_prime_from_classification (N M p : ℕ)
    (hp : p>1) (hN : p∣N) (hM : p∣M)
    (hcl : (N,M)∈exceptionalPairs ∨ (M,N)∈exceptionalPairs) : False := by
  have hG : Nat.gcd N M=1 := by
    rcases hcl with h|h
    · exact pair_gcd N M h
    · rw [Nat.gcd_comm]
      exact pair_gcd M N h
  have hd := Nat.dvd_gcd hN hM
  rw [hG] at hd
  have h1 := Nat.dvd_one.mp hd
  omega

theorem pure_two_endpoint_pairs : (5:ℕ)-1=2^2 ∧ (5:ℕ)+1=2*3 ∧
    (17:ℕ)-1=2^4 ∧ (17:ℕ)+1=2*3^2 ∧ Nat.gcd 5 17=1 := by decide

#print axioms pure_two_endpoint_pairs
#print axioms nilpotent_binomial
#print axioms nilpotent_inverse
#print axioms unique_half
#print axioms mersenne_size_impossible
#print axioms alternating_lower
#print axioms order_3_mod5
#print axioms order_3_mod7
#print axioms order_3_mod17
#print axioms order_5_mod3
#print axioms order_11_mod3
#print axioms fermat_exception
#print axioms ljunggren_exception
#print axioms table_factorizations
#print axioms table_coprime
#print axioms pair_gcd
#print axioms no_common_prime_from_classification
end FullTwoPrimeEndpoints850
