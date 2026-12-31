import Gcd37
namespace Cubic850.N37
open Finset Nat
set_option maxHeartbeats 1500000

theorem factValBlock {p m r : ℕ} (hp : p.Prime) (hm : m<p) (hr : r<p) :
    padicValNat p (p*m+r).factorial=m := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_factorial_mul_add m hr,padicValNat_factorial_mul,
    padicValNat.eq_zero_of_not_dvd (notDvdFact hp hm),zero_add]

/-- At each residual interval, both signs have a multiple of p
at an index no greater than 2r-p. -/
theorem residualWitness {p r : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : r<p) (hu : 2*p≤3*r) :
    (∃ i≤2*r-p, p ∣ 3*r+1-3*i) ∧ (∃ i≤2*r-p, p ∣ 3*r-1-3*i) := by
  have hp3 : ¬3 ∣ p := by
    intro h3
    rcases (Nat.dvd_prime hp).mp h3 with hh|hh <;> omega
  have hmod : p%3=1 ∨ p%3=2 := by omega
  have hs : 2*p<3*r := by omega
  rcases hmod with h|h
  · constructor
    · refine ⟨(3*r+1-p)/3,by omega,1,?_⟩;omega
    · refine ⟨(3*r-1-2*p)/3,by omega,2,?_⟩;omega
  · constructor
    · refine ⟨(3*r+1-2*p)/3,by omega,2,?_⟩;omega
    · refine ⟨(3*r-1-p)/3,by omega,1,?_⟩;omega

/-- Kummer carry for p in (n/2,3n/5], k=l or p+l. -/
theorem secondCarry {p r k l : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : r<p) (hu : 2*p≤3*r) (hk : k≤p+r) (hl : l≤2*r-p)
    (hkl : k=l ∨ k=p+l) :
    p ∣ (2*(p+r)-k).choose (p+r) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hrl : l≤r := by omega
  have hf1 : padicValNat p (p+r).factorial=1 := by
    simpa using factValBlock hp (show 1<p by omega) hr
  have hne := Nat.choose_ne_zero (show p+r≤2*(p+r)-k by omega)
  have he := Nat.choose_mul_factorial_mul_factorial (show p+r≤2*(p+r)-k by omega)
  have hv := congrArg (padicValNat p) he
  rw [padicValNat.mul (mul_ne_zero hne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul hne (Nat.factorial_ne_zero _),hf1] at hv
  have ht : 2*r-p-l<p := by omega
  have hn : 0 < (2*(p+r)-k).choose (p+r) := Nat.pos_of_ne_zero hne
  have hc : 1≤padicValNat p ((2*(p+r)-k).choose (p+r)) := by
    rcases hkl with rfl|rfl
    · have h1 : 2*(p+r)-k-(p+r)=p*1+(r-k) := by omega
      have h2 : 2*(p+r)-k=p*3+(2*r-p-k) := by omega
      have H1 : padicValNat p (2*(p+r)-k-(p+r)).factorial=1 := by rw [h1,factValBlock hp (show 1<p by omega) (show r-k<p by omega)]
      have H2 : padicValNat p (2*(p+r)-k).factorial=3 := by rw [h2,factValBlock hp (show 3<p by omega) ht]
      rw [H1,H2] at hv
      omega
    · have h1 : 2*(p+r)-(p+l)-(p+r)=p*0+(r-l) := by omega
      have h2 : 2*(p+r)-(p+l)=p*2+(2*r-p-l) := by omega
      have H1 : padicValNat p (2*(p+r)-(p+l)-(p+r)).factorial=0 := by rw [h1,factValBlock hp (show 0<p by omega) (show r-l<p by omega)]
      have H2 : padicValNat p (2*(p+r)-(p+l)).factorial=2 := by rw [h2,factValBlock hp (show 2<p by omega) ht]
      rw [H1,H2] at hv
      omega
  simpa using ((padicValNat_dvd_iff_le hne).mpr hc : p^1 ∣ (2*(p+r)-k).choose (p+r))

/-- Divisibility by p² when two distinct indices supply one factor each. -/
theorem twoProdDvd {p k i j : ℕ} (f : ℕ → ℕ) (hi : i<k) (hj : j<k)
    (hij : i≠j) (H1 : p ∣ f i) (H2 : p ∣ f j) :
    p^2 ∣ ∏ a ∈ range k, f a := by
  have hm := mem_range.mpr hi
  have hm' : j ∈ (range k).erase i := mem_erase.mpr ⟨Ne.symm hij,mem_range.mpr hj⟩
  have hP := dvd_trans H2 (Finset.dvd_prod_of_mem f hm')
  rw [pow_two,←Finset.prod_erase_mul _ f hm]
  exact mul_dvd_mul hP H1

/-- The extra interval: every scaled integer coefficient is divisible
by p when n=p+r and 2p≤3r<p*3. Both signs share the same mechanism. -/
theorem secondCommon {p r k D C₁ C₂ : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : r<p) (hu : 2*p≤3*r) (hk : k≤p+r)
    (h1 : (3^k*k.factorial)*C₁=D*(∏ i ∈ range k,(3*(p+r)+1-3*i)) * (2*(p+r)-k).choose (p+r))
    (h2 : (3^k*k.factorial)*C₂=D*(∏ i ∈ range k,(3*(p+r)-1-3*i)) * (2*(p+r)-k).choose (p+r)) :
    p ∣ C₁ ∧ p ∣ C₂ := by
  letI : Fact p.Prime := ⟨hp⟩
  let n := p+r
  let l := if k<p then k else k-p
  let m := if k<p then 0 else 1
  have hkl : k=l ∨ k=p+l := by dsimp [l];split <;> omega
  have hlde : l<p := by dsimp [l];split <;> omega
  have he : k=p*m+l := by
    dsimp [m,l];split <;> simp <;> omega
  have hm : m<p := by dsimp [m];split <;> omega
  have hp3 : ¬ p ∣ 3 := by intro h;have := Nat.le_of_dvd (by decide : 0<3) h;omega
  have hv : padicValNat p (3^k*k.factorial)=m := by
    rw [padicValNat.mul (by positivity : 3^k≠0) (Nat.factorial_ne_zero _),
      padicValNat.eq_zero_of_not_dvd (fun h => hp3 (hp.dvd_of_dvd_pow h)),zero_add]
    rw [he,factValBlock hp hm hlde]
  obtain ⟨⟨i,hi,Hi⟩,⟨j,hj,Hj⟩⟩ := residualWitness hp hp5 hr hu
  let F : ℕ → ℕ := fun a => 3*(p+r)+1-3*a
  let G : ℕ → ℕ := fun a => 3*(p+r)-1-3*a
  have hF0 : p ∣ F i := by
    obtain ⟨v,hv⟩ := Hi
    use v+3
    dsimp [F];rw [show 3*(p+r)+1-3*i=3*p+(3*r+1-3*i) by omega,hv]
    ring
  have hG0 : p ∣ G j := by
    obtain ⟨v,hv⟩ := Hj
    use v+3
    dsimp [G];rw [show 3*(p+r)-1-3*j=3*p+(3*r-1-3*j) by omega,hv]
    ring
  have hF1 : p ∣ F (p+i) := by simpa [F,show 3*(p+r)+1-3*(p+i)=3*r+1-3*i by omega] using Hi
  have hG1 : p ∣ G (p+j) := by simpa [G,show 3*(p+r)-1-3*(p+j)=3*r-1-3*j by omega] using Hj
  have aux (f : ℕ → ℕ) (v : ℕ) (hv0 : v≤2*r-p) (h0 : p ∣ f v)
      (h1 : p ∣ f (p+v)) :
      p^(m+1) ∣ (∏ i ∈ range k,f i)*(2*(p+r)-k).choose (p+r) := by
    by_cases H : k<p
    · have hm0 : m=0 := by simp [m,H]
      have hll : l=k := by simp [l,H]
      rw [hm0,zero_add,pow_one]
      by_cases hl : l≤2*r-p
      · exact dvd_mul_of_dvd_right (secondCarry hp hp5 hr hu hk hl hkl) _
      · exact dvd_mul_of_dvd_left (dvd_trans h0 (Finset.dvd_prod_of_mem f (mem_range.mpr (by omega)))) _
    · have hm1 : m=1 := by simp [m,H]
      have hll : l=k-p := by simp [l,H]
      rw [hm1,show 1+1=2 by decide]
      have h0' : p ∣ ∏ i ∈ range k,f i :=
        dvd_trans h0 (Finset.dvd_prod_of_mem f (mem_range.mpr (by omega)))
      by_cases hl : l≤2*r-p
      · rw [pow_two]
        exact mul_dvd_mul h0' (secondCarry hp hp5 hr hu hk hl hkl)
      · exact dvd_mul_of_dvd_left (twoProdDvd f (by omega) (by omega) (by omega) h0 h1) _
  have finish (C D E : ℕ) (h : (3^k*k.factorial)*C=D*E)
      (H : p^(m+1) ∣ E) : p ∣ C := by
    by_cases hC : C=0
    · simp [hC]
    have H' : p^(m+1) ∣ (3^k*k.factorial)*C := by rw [h];exact dvd_mul_of_dvd_right H _
    have hpos : (3^k*k.factorial)≠0 := by positivity
    have Hval := (padicValNat_dvd_iff_le (mul_ne_zero hpos hC)).mp H'
    rw [padicValNat.mul hpos hC,hv] at Hval
    have hV : 1≤padicValNat p C := by omega
    simpa using ((padicValNat_dvd_iff_le hC).mpr hV : p^1 ∣ C)
  constructor
  · apply finish C₁ D ((∏ i ∈ range k,F i)*(2*(p+r)-k).choose (p+r)) (by simpa [F,mul_assoc] using h1)
    exact aux F i hi hF0 hF1
  · apply finish C₂ D ((∏ i ∈ range k,G i)*(2*(p+r)-k).choose (p+r)) (by simpa [G,mul_assoc] using h2)
    exact aux G j hj hG0 hG1
end Cubic850.N37
#print axioms Cubic850.N37.residualWitness
#print axioms Cubic850.N37.secondCarry
#print axioms Cubic850.N37.secondCommon
