import PairSymbol107

/-! The two endpoint multipliers are coprime. Each of their prime
divisors divides T+1, including the prime two. -/
namespace Stage107
open Stage98 Stage95 Stage106
set_option maxHeartbeats 1500000

theorem rowsSymbol107 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x) :
    ∃ A C : ℕ, 1<A ∧ 1<C ∧ A.Coprime C ∧ y=x*A ∧ y+2=(x+2)*C ∧
      2*A=2+t*(x+1)*(x+2) ∧ 2*C=2+t*(x+1)*x ∧
      (∀ p : ℕ, p.Prime → p∣A → p∣x ∧ p∣t+1) ∧
      (∀ p : ℕ, p.Prime → p∣C → p∣x+2 ∧ p∣t+1) := by
  obtain ⟨A,hA⟩ := (show x∣y from hm 0 (by decide))
  obtain ⟨C,hC⟩ := hm 2 (by decide)
  have he : 2*y=2*x+t*(x*(x+1)*(x+2)) := by unfold block95 at ht; omega
  have ha : 2*A=2+t*(x+1)*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [he,hA]
  have hc : 2*C=2+t*(x+1)*x := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [he,hC]
  have hax (p : ℕ) (hp : p.Prime) (hd : p∣A) : p∣x := by
    exact (hs 0 (by decide) p hp).mpr (show p∣y by rw [hA]; exact dvd_mul_of_dvd_right hd _)
  have hcx (p : ℕ) (hp : p.Prime) (hd : p∣C) : p∣x+2 := by
    exact (hs 2 (by decide) p hp).mpr (by rw [hC]; exact dvd_mul_of_dvd_right hd _)
  have hcop : A.Coprime C := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpc
    have hu := (hax p hp hpa)
    have hv := (hcx p hp hpc)
    have h2 := (Nat.dvd_add_right hu).mp hv
    have := hp.two_le
    have := Nat.le_of_dvd (by decide : 0<2) h2
    have hp2 : p=2 := by omega
    subst p
    have ha4 : 4∣y := by rw [hA]; exact mul_dvd_mul hu hpa
    have hc4 : 4∣y+2 := by rw [hC]; exact mul_dvd_mul hv hpc
    omega
  refine ⟨A,C,Nat.lt_of_mul_lt_mul_left (a:=x) (by omega),
    Nat.lt_of_mul_lt_mul_left (a:=x+2) (by omega),hcop,hA,hC,ha,hc,?_,?_⟩
  · intro p hp hd
    have hu := hax p hp hd
    have hh : p∣2*(t+1) := by
      apply (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hu (x+3)) t)).mp
      rw [show 2*(t+1)+t*(x*(x+3))=2*A by rw [ha]; ring]
      exact dvd_mul_of_dvd_right hd _
    refine ⟨hu,?_⟩
    rcases hp.dvd_mul.mp hh with h|h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      by_contra ht'
      have ht2 : 2∣t := by omega
      have hh2 : 4∣t*(x+1)*(x+2) := mul_dvd_mul
        (dvd_mul_of_dvd_left ht2 _) (by omega : 2∣x+2)
      omega
    exact h
  intro p hp hd
  have hu := hcx p hp hd
  have hh : p∣2*(t+1) := by
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hu (x-1)) t)).mp
    have he' : 2*(t+1)+t*((x+2)*(x-1))=2*C := by
      rw [hc]
      linarith only [congrArg (fun a => t*((x+2)*a)) (Nat.sub_add_cancel hx)]
    rw [he']
    exact dvd_mul_of_dvd_right hd _
  refine ⟨hu,?_⟩
  rcases hp.dvd_mul.mp hh with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    by_contra ht'
    have ht2 : 2∣t := by omega
    have hh2 : 4∣t*(x+1)*x := mul_dvd_mul (dvd_mul_of_dvd_left ht2 _) (by omega : 2∣x)
    omega
  exact h
end Stage107
