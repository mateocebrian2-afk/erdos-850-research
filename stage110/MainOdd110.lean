import PeriodOdd110
import LocalOdd110

/-! No external sieve assumption in the odd endpoint criterion. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem residuePair {K B p : ℕ} (h : p∣2*B+K) :
    (2*(B%p)+K%p)%p=0 := by
  have hb : B%p ≡ B [MOD p] := Nat.mod_mod _ _
  have hk : K%p ≡ K [MOD p] := Nat.mod_mod _ _
  exact Nat.dvd_iff_mod_eq_zero.mp ((((hb.mul_left 2).add hk).dvd_iff (dvd_refl _)).mpr h)

theorem oddSieve110 {q u a b X : ℕ} (hq : q=3*2^u+1)
    (hq5 : q%5=2 ∨ q%5=3) (hk5 : q^(a+1)%5=1 ∨ q^(a+1)%5=4)
    (hb : Odd (b+1)) (h9 : 9∣2*q^(b+1)+q^(a+1))
    (he : 2*q^(b+1)+q^(a+1)=(q^(a+1)+2)*X^2)
    (hs : ∀ p : ℕ, p.Prime → p≠2 → localOdd109 q (q^(a+1)) (q^(b+1)) p) : False := by
  have hb5 := squareFiveOdd110 hq5 hb
  have h25 := liftFiveOdd110 he hb5 hk5 (hs 5 Nat.prime_five (by decide))
  have hh : treeOdd110 rowsOdd110 1 (u%1) (a%1) (b%1)=true := by
    apply branchOdd110 hq hq5 certOkOdd110
    intro i hi p hp
    by_cases h : p=5
    · subst p
      simp only [goodOdd110,beq_iff_eq,if_true,Bool.and_eq_true,Bool.or_eq_true]
      exact ⟨⟨hq5,hk5⟩,hb5⟩
    by_cases h' : p=9
    · subst p
      exact beq_iff_eq.mpr (residuePair h9)
    by_cases h'' : p=25
    · subst p
      exact beq_iff_eq.mpr (residuePair h25)
    have hpp : p.Prime ∧ p≠2 := by
      have hh : p=7 ∨ p=13 ∨ p=11 ∨ p=31 ∨ p=61 ∨ p=19 ∨ p=37 ∨ p=181 ∨ p=41 ∨ p=73 := by
        simp only [rowsOdd110,List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl <;>
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp <;> omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact trueLocalOdd110 h h' h'' (hs p hpp.1 hpp.2)
  simp only [Nat.mod_one,emptyOdd110] at hh
  contradiction

theorem fixedEndpointOdd110 {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) :
    ∃ i p : ℕ, (i=0 ∨ i=2) ∧ p.Prime ∧ p≠2 ∧ p∣x+i ∧
      ¬p∣T+1 ∧ (y+i).factorization p=(x+i).factorization p := by
  rcases fixedEndpointOdd109 hx hxy hs hd ht hT ho hc with h|h
  · exact h
  obtain ⟨q,a,b,u,_,ha,hab,hK,hB,hbo,hq5,hq,_,hk5,h9,hp⟩ := h
  obtain ⟨B,hb,hb',he,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [hb',Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hB
  have heq : 2*q^b+K=(K+2)*(x+1)^2 := by rw [hB,hT] at he;omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  rw [hK] at hk5 h9 heq hp
  exact False.elim (oddSieve110 hq hq5 hk5 hbo h9 heq hp)
end Stage110
