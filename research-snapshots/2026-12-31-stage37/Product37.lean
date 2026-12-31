import Second37
namespace Cubic850.N37
open Finset Nat
set_option maxHeartbeats 600000

def goodPrimes (n : ℕ) : Finset ℕ :=
  (range (2*n+1)).filter (fun p => p.Prime ∧
    ((n<p ∧ 2*p≤3*n) ∨ (n<2*p ∧ 5*p≤3*n)))

def gcdScale (n : ℕ) : ℕ := ∏ p ∈ goodPrimes n, p

theorem productDvd {S : Finset ℕ} {C : ℕ} (hP : ∀ p∈S, p.Prime)
    (hC : ∀ p∈S, p ∣ C) : (∏ p ∈ S,p) ∣ C := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [prod_insert hpS]
    have hp := hP p (mem_insert_self _ _)
    have hS : ∀ q∈S,q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hC' : ∀ q∈S,q∣C := fun q hq => hC q (mem_insert_of_mem hq)
    have hnd : ¬ p ∣ ∏ q ∈ S,q := by
      intro hd
      obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finset_prod_iff (fun q : ℕ => q)).mp hd
      rcases (Nat.dvd_prime (hS q hq)).mp hpq with h|h
      · have := hp.two_le;omega
      · exact hpS (h ▸ hq)
    exact (hp.coprime_iff_not_dvd.mpr hnd).mul_dvd_of_dvd_of_dvd
      (hC p (mem_insert_self _ _)) (ih hS hC')

/-- Both prime intervals combined, for every degree n≥10 and all k≤n.
The explicitly provided equations describe the exact integer coefficients. -/
theorem fullCommon {n k D C₁ C₂ : ℕ} (hn : 10≤n) (hk : k≤n)
    (h1 : (3^k*k.factorial)*C₁=D*(∏ i ∈ range k,(3*n+1-3*i)) * (2*n-k).choose n)
    (h2 : (3^k*k.factorial)*C₂=D*(∏ i ∈ range k,(3*n-1-3*i)) * (2*n-k).choose n) :
    gcdScale n ∣ C₁ ∧ gcdScale n ∣ C₂ := by
  have hp (p : ℕ) (h : p∈goodPrimes n) : p.Prime := ((mem_filter.mp h).2).1
  have hc (p : ℕ) (h : p∈goodPrimes n) : p∣C₁ ∧ p∣C₂ := by
    rcases (mem_filter.mp h).2.2 with ⟨hpn,hup⟩|⟨hpn,hup⟩
    · exact commonPrime (hp p h) (by omega) hpn hup hk h1 h2
    · let r := n-p
      have E : p+r=n := by dsimp [r];omega
      have rlt : r<p := by omega
      have hup' : 2*p≤3*r := by omega
      have hk' : k≤p+r := by omega
      refine secondCommon (D:=D) (hp p h) (by omega) rlt hup' hk' ?_ ?_
      · simpa only [E] using h1
      · simpa only [E] using h2
  exact ⟨productDvd hp (fun p h => (hc p h).1),productDvd hp (fun p h => (hc p h).2)⟩

end Cubic850.N37
#print axioms Cubic850.N37.productDvd
#print axioms Cubic850.N37.fullCommon
