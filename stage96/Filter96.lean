import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

namespace Stage96
set_option maxHeartbeats 1600000

/-- w is a representative of the square class at one position. -/
def represents96 (x y w : ℕ) : Prop := ∃ t : ℕ, t^2*w = x*y

/-- n is a modulus and q is a prime dividing n. -/
def slot96 (n q x y w : ℕ) : Bool :=
  decide (q ∣ x ↔ q ∣ y) &&
    (List.range n).any (fun t => (t^2*w)%n == (x*y)%n)

def fits96 (n q a b c : ℕ) : Bool :=
  (List.range n).any fun x => (List.range n).any fun y =>
    slot96 n q x y a && slot96 n q (x+1) (y+1) b && slot96 n q (x+2) (y+2) c

def passes96 (a b c : ℕ) : Bool :=
  fits96 3 3 a b c && fits96 5 5 a b c && fits96 7 7 a b c && fits96 16 2 a b c

private theorem slotTrue {n q x y i w : ℕ} (hn : 0<n) (hq : q∣n)
    (hp : q ∣ x+i ↔ q ∣ y+i) (hw : represents96 (x+i) (y+i) w) :
    slot96 n q (x%n+i) (y%n+i) w = true := by
  obtain ⟨t,ht⟩ := hw
  have ha := (Nat.mod_modEq x n).add_right i
  have hb := (Nat.mod_modEq y n).add_right i
  simp only [slot96,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.mem_range,beq_iff_eq]
  refine ⟨(ha.dvd_iff hq).trans (hp.trans (hb.dvd_iff hq).symm),t%n,Nat.mod_lt _ hn,?_⟩
  have h := ((Nat.mod_modEq t n).pow 2).mul_right w
  rw [ht] at h
  exact h.trans (ha.mul hb).symm

theorem passesOfSupport96 {x y a b c : ℕ}
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p≤7 → (p∣x+i ↔ p∣y+i))
    (ha : represents96 x y a)
    (hb : represents96 (x+1) (y+1) b) (hc : represents96 (x+2) (y+2) c) :
    passes96 a b c = true := by
  have ok (n q : ℕ) (hn : 0<n) (hq : q∣n) (hp : q.Prime) (hl : q≤7) : fits96 n q a b c = true := by
    refine List.any_eq_true.mpr ⟨x%n,List.mem_range.mpr (Nat.mod_lt _ hn),
      List.any_eq_true.mpr ⟨y%n,List.mem_range.mpr (Nat.mod_lt _ hn),?_⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨slotTrue hn hq (hs 0 (by decide) q hp hl) ha,slotTrue hn hq (hs 1 (by decide) q hp hl) hb⟩,
      slotTrue hn hq (hs 2 (by decide) q hp hl) hc⟩
  unfold passes96
  rw [ok 3 3 (by decide) (by decide) (by decide) (by decide),ok 5 5 (by decide) (by decide) (by decide) (by decide),
    ok 7 7 (by decide) (by decide) (by decide) (by decide),ok 16 2 (by decide) (by decide) (by decide) (by decide)]
  rfl

/-- The expected local conditions can be tested for any finite pool. -/
def rejected96 (pool : List ℕ) : Bool :=
  pool.all fun a => pool.all fun b => pool.all fun c =>
    a == b || a == c || b == c || !(passes96 a b c)

def pool96 : List ℕ := (List.range 211).filter (fun a => decide (a ∣ 210))

theorem memPool96 {w : ℕ} (hw : w∣210) : w ∈ pool96 := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hw)),decide_eq_true hw⟩

theorem normalized96 {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (h : ∀ p : ℕ, p.Prime → 11 ≤ p → ((x*y).factorization p)%2 = 0) :
    ∃ w ∈ pool96, represents96 x y w := by
  obtain ⟨w,t,hw,ht,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hx hy)
  refine ⟨w,memPool96 ?_,t,he⟩
  have sub : w.primeFactors ⊆ Nat.primeFactors 210 := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have h1 := Nat.factorization_eq_one_of_squarefree hs pr (Nat.dvd_of_mem_primeFactors hp)
    by_cases h11 : 11 ≤ p
    · have h2 := h p pr h11
      rw [←he,Nat.factorization_mul (by positivity) hw.ne',Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,h1] at h2
      omega
    have sm : (List.range 11).all (fun n => decide (Nat.Prime n → n∣210)) = true := by decide
    have hh := of_decide_eq_true (List.all_eq_true.mp sm p (List.mem_range.mpr (by omega)))
    exact Nat.mem_primeFactors.mpr ⟨pr,hh pr,by decide⟩
  have d := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd 210)
  simpa only [id_eq,Nat.prod_primeFactors_of_squarefree hs] using d

end Stage96
