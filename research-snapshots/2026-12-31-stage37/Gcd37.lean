import Bridge37
namespace Cubic850.N37
open Finset Nat
set_option maxHeartbeats 800000

theorem notDvdFact {p m : ℕ} (hp : p.Prime) (h : m < p) : ¬ p ∣ m ! := by
  induction m with
  | zero => simpa [Nat.factorial_zero] using hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · have := Nat.le_of_dvd (by omega : 0 < m+1) hd
      omega
    · exact ih (by omega) hd

/-- All primes in (n,3n/2] divide the binomial factor, or both
arithmetic progressions making up the generalized binomial factors. -/
theorem intervalWitness {n p k : ℕ} (hp : p.Prime) (hn : 4≤n)
    (hpn : n<p) (hup : 2*p≤3*n) (hk : k≤n) :
    p ∣ (2*n-k).choose n ∨
      ((∃ i<k, p ∣ 3*n+1-3*i) ∧ (∃ i<k, p ∣ 3*n-1-3*i)) := by
  by_cases h : p≤2*n-k
  · left
    have H := Nat.choose_mul_factorial_mul_factorial (show n≤2*n-k by omega)
    have hd := Nat.dvd_factorial hp.pos h
    rw [← H] at hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · rcases hp.dvd_mul.mp hd with hd|hd
      · exact hd
      · exact False.elim (notDvdFact hp hpn hd)
    · exact False.elim (notDvdFact hp (show 2*n-k-n<p by omega) hd)
  · right
    have hp3 : ¬ 3 ∣ p := by
      intro h3
      rcases (Nat.dvd_prime hp).mp h3 with h3|h3 <;> omega
    have hpmod : p%3=1 ∨ p%3=2 := by omega
    have hs : 2*p<3*n := by omega
    rcases hpmod with hm|hm
    · constructor
      · refine ⟨(3*n+1-p)/3,by omega,?_⟩
        use 1
        omega
      · refine ⟨(3*n-1-2*p)/3,by omega,?_⟩
        use 2
        omega
    · constructor
      · refine ⟨(3*n+1-2*p)/3,by omega,?_⟩
        use 2
        omega
      · refine ⟨(3*n-1-p)/3,by omega,?_⟩
        use 1
        omega

/-- If the plus/minus scaled generalized binomial coefficient is integral,
every prime of the specified interval divides it, regardless of scale D.
We keep the integrality equation explicit. -/
theorem commonPrime {n p k D C₁ C₂ : ℕ} (hp : p.Prime) (hn : 4≤n)
    (hpn : n<p) (hup : 2*p≤3*n) (hk : k≤n)
    (h1 : (3^k*k !)*C₁=D*(∏ i ∈ range k,(3*n+1-3*i)) * (2*n-k).choose n)
    (h2 : (3^k*k !)*C₂=D*(∏ i ∈ range k,(3*n-1-3*i)) * (2*n-k).choose n) :
    p ∣ C₁ ∧ p ∣ C₂ := by
  have hp3 : ¬ p ∣ 3 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<3) h
    omega
  have hd : ¬ p ∣ 3^k*k ! := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact hp3 (hp.dvd_of_dvd_pow h)
    · exact notDvdFact hp (show k<p by omega) h
  rcases intervalWitness hp hn hpn hup hk with H|⟨⟨i,hi,Hi⟩,⟨j,hj,Hj⟩⟩
  · constructor
    · have h : p ∣ (3^k*k !)*C₁ := by rw [h1];exact dvd_mul_of_dvd_right H _
      exact (hp.dvd_mul.mp h).resolve_left hd
    · have h : p ∣ (3^k*k !)*C₂ := by rw [h2];exact dvd_mul_of_dvd_right H _
      exact (hp.dvd_mul.mp h).resolve_left hd
  · have H1 : p ∣ ∏ i ∈ range k,(3*n+1-3*i) :=
      dvd_trans Hi (Finset.dvd_prod_of_mem _ (mem_range.mpr hi))
    have H2 : p ∣ ∏ i ∈ range k,(3*n-1-3*i) :=
      dvd_trans Hj (Finset.dvd_prod_of_mem _ (mem_range.mpr hj))
    constructor
    · have h : p ∣ (3^k*k !)*C₁ := by rw [h1];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right H1 _) _
      exact (hp.dvd_mul.mp h).resolve_left hd
    · have h : p ∣ (3^k*k !)*C₂ := by rw [h2];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right H2 _) _
      exact (hp.dvd_mul.mp h).resolve_left hd
end Cubic850.N37
#print axioms Cubic850.N37.intervalWitness
#print axioms Cubic850.N37.commonPrime
