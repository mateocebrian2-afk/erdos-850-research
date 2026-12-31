import Residue39
namespace Quintic850.N39
open Finset Nat
set_option maxHeartbeats 1000000

def factor (n k : ℕ) (s : Bool) : ℕ :=
  (∏ i ∈ range k, ((if s then 5*n+1 else 5*n-1)-5*i)) * (2*n-k).choose n

def den (k : ℕ) : ℕ := 5^k*k.factorial

def index5 (p n : ℕ) (s : Bool) : ℕ :=
  if s then plusIndex p (n%p) (rho5 p) else minusIndex p (n%p) (rho5 p)

theorem indexSpec {p n : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hn : 1≤n) (s : Bool) :
    index5 p n s<p ∧
      (5*index5 p n s ≡ (if s then 5*n+1 else 5*n-1) [MOD p]) := by
  obtain ⟨hz,hzp,H⟩ := rho5Spec hp hp7
  have E := (Nat.mod_modEq n p).mul_left 5
  cases s
  · simp only [index5,Bool.false_eq_true,if_false,minusIndex]
    refine ⟨Nat.mod_lt _ hp.pos,?_⟩
    apply ((Nat.mod_modEq _ p).mul_left 5).trans
    have H0 : 5*p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have H1 : 5*(n%p+p) ≡ 5*n [MOD p] := by
      rw [mul_add]
      simpa using E.add H0
    have H2 : 5*(n%p+p-rho5 p)+5*rho5 p ≡ (5*n-1)+1 [MOD p] := by
      rw [←mul_add,show n%p+p-rho5 p+rho5 p=n%p+p by omega,
        show 5*n-1+1=5*n by omega]
      exact H1
    exact H.add_right_cancel H2
  · simp only [index5,if_true,plusIndex]
    refine ⟨Nat.mod_lt _ hp.pos,?_⟩
    apply ((Nat.mod_modEq _ p).mul_left 5).trans
    rw [mul_add]
    exact E.add H

theorem factorNe {n k : ℕ} (hk : k≤n) (s : Bool) : factor n k s ≠ 0 := by
  unfold factor
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have H := mem_range.mp hi
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  · exact Nat.choose_ne_zero (by omega)

/-- Exact valuation formula for either scaled integer coefficient, with p≥7,
    p²>5n+1, and arbitrary quotient n/p. -/
theorem coeffVal {p n k D C : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hn : 1≤n)
    (hB : 5*n+1<p*p) (hk : k≤n) (hD : ¬p∣D) (s : Bool)
    (he : den k*C=D*factor n k s) :
    padicValNat p C=
      carry p (n%p) (k%p)+(if index5 p n s<k%p then 1 else 0) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hD0 : D≠0 := by intro h; exact hD (h ▸ dvd_zero p)
  have hc : C≠0 := by
    intro h; rw [h,mul_zero] at he
    exact mul_ne_zero hD0 (factorNe hk s) he.symm
  have hcop : Nat.Coprime p 5 := hp.coprime_iff_not_dvd.mpr (by
    intro h; have := Nat.le_of_dvd (by decide : 0<5) h;omega)
  have hd : padicValNat p (den k)=k/p := by
    unfold den
    rw [padicValNat.mul (by positivity : 5^k≠0) (Nat.factorial_ne_zero _),
      padicValNat.eq_zero_of_not_dvd (fun h => (hp.coprime_iff_not_dvd.mp hcop) (hp.dvd_of_dvd_pow h)),
      zero_add,factVal hp (by omega)]
  have E := congrArg (padicValNat p) he
  rw [padicValNat.mul (by unfold den;positivity : den k≠0) hc,hd,
    padicValNat.mul hD0 (factorNe hk s),padicValNat.eq_zero_of_not_dvd hD,zero_add] at E
  obtain ⟨ht,H⟩ := indexSpec hp hp7 hn s
  let A := if s then 5*n+1 else 5*n-1
  have hA (i : ℕ) (hi : i<k) : 5*i<A := by cases s <;> dsimp [A] <;> omega
  have hA' : A<p*p := by cases s <;> dsimp [A] <;> omega
  have P := progressionVal hp (by decide : 0<5) hcop hA hA' ht H
  have P0 : (∏ i ∈ range k, (A-5*i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact Nat.sub_ne_zero_of_lt (hA i (mem_range.mp hi))
  unfold factor at E
  change k/p+padicValNat p C=padicValNat p ((∏ i ∈ range k, (A-5*i))*(2*n-k).choose n) at E
  rw [padicValNat.mul P0 (Nat.choose_ne_zero (by omega)),P,
    chooseVal hp hk (by omega),subResidue hp.pos hk] at E
  unfold carry
  omega

/-- All the large-prime content is characterized by the exact interval.
    Merely taking k=n already detects every failed prime in this range. -/
theorem commonIff {p n D : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hn : 1≤n)
    (hB : 5*n+1<p*p) (hD : ¬p∣D) (C : Bool → ℕ → ℕ)
    (he : ∀ s k, k≤n → den k*C s k=D*factor n k s) :
    (∀ s k, k≤n → p∣C s k) ↔
      (rho5 p≤n%p ∧ p-rho5 p≤n%p) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hz,hzp,H⟩ := rho5Spec hp hp7
  have hr := Nat.mod_lt n hp.pos
  have hval (s k) (hk : k≤n) := coeffVal hp hp7 hn hB hk hD s (he s k hk)
  have C0 (s k) (hk : k≤n) : C s k≠0 := by
    have H := he s k hk
    intro h; rw [h,mul_zero] at H
    exact mul_ne_zero (show D≠0 by intro e; exact hD (by rw [e]; exact dvd_zero p)) (factorNe hk s) H.symm
  constructor
  · intro H
    have P := one_le_padicValNat_of_dvd (C0 true n le_rfl) (H true n le_rfl)
    have M := one_le_padicValNat_of_dvd (C0 false n le_rfl) (H false n le_rfl)
    rw [hval true n le_rfl] at P
    rw [hval false n le_rfl] at M
    have hc : carry p (n%p) (n%p)=0 := by simp [carry,not_le.mpr hr]
    rw [hc,zero_add] at P M
    simp only [index5,if_true,Bool.false_eq_true,if_false] at P M
    have h₁ : plusIndex p (n%p) (rho5 p)<n%p := by by_contra h; simp [h] at P
    have h₂ : minusIndex p (n%p) (rho5 p)<n%p := by by_contra h; simp [h] at M
    exact (indicesSmall hp.pos hr hz hzp).mp ⟨h₁,h₂⟩
  · intro H s k hk
    have I := (localCriterion hp.pos hr hz hzp).mpr H (k%p) (Nat.mod_lt _ hp.pos)
    rw [← pow_one p]
    apply (padicValNat_dvd_iff_le (C0 s k hk)).mpr
    rw [hval s k hk]
    cases s
    · exact I.2
    · exact I.1

theorem commonExponentOne {p n D : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hn : 1≤n)
    (hB : 5*n+1<p*p) (hD : ¬p∣D) (C : Bool → ℕ → ℕ)
    (he : ∀ s k, k≤n → den k*C s k=D*factor n k s) :
    (∀ s k, k≤n → p^2∣C s k) → False := by
  letI : Fact p.Prime := ⟨hp⟩
  have hC : C true n≠0 := by
    intro h
    have H := he true n le_rfl
    rw [h,mul_zero] at H
    exact mul_ne_zero (show D≠0 by intro e; exact hD (by rw [e]; exact dvd_zero p)) (factorNe le_rfl true) H.symm
  intro H
  have K := (padicValNat_dvd_iff_le hC).mp (H true n le_rfl)
  rw [coeffVal hp hp7 hn hB le_rfl hD true (he true n le_rfl)] at K
  have hc : carry p (n%p) (n%p)=0 := by simp [carry,not_le.mpr (Nat.mod_lt n hp.pos)]
  rw [hc,zero_add] at K
  split_ifs at K <;> omega

end Quintic850.N39
#print axioms Quintic850.N39.coeffVal
#print axioms Quintic850.N39.commonIff
#print axioms Quintic850.N39.commonExponentOne
