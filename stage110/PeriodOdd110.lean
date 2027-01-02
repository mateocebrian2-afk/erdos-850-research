import TreeOdd110
import FixedOdd109

/-! Check actual periods on all residues, including the zero base.
For the composite moduli the base is a unit. -/
namespace Stage110
set_option maxHeartbeats 5000000

def certOdd110 (m p : ℕ) : Bool :=
  0 < p && 2^m%p == 1%p &&
  (List.range p).all fun r =>
    (p == 9 && r%3 == 0) || (p == 25 && r%5 == 0) || r^(m+1)%p == r%p

def fullCertOdd110 : List (ℕ × List ℕ) → ℕ → Bool
  | [], _ => true
  | (k,ps)::s, m => 0 < k && ps.all (certOdd110 (m*k)) && fullCertOdd110 s (m*k)

theorem certOkOdd110 : fullCertOdd110 rowsOdd110 1 = true := by decide +kernel

theorem powOdd110 {m p q : ℕ} (h : q^(m+1) ≡ q [MOD p]) (i j : ℕ) :
    q^(i+m*j+1) ≡ q^(i+1) [MOD p] := by
  induction j with
  | zero => simp only [mul_zero,add_zero];exact Nat.ModEq.refl _
  | succ j ih =>
    rw [mul_add,mul_one,←add_assoc,add_assoc _ m 1,pow_add q _ (m+1)]
    have hh := h.mul_left (q^(i+m*j))
    rw [←pow_succ] at hh
    exact hh.trans ih

theorem periodicOdd110 {m p q u : ℕ} (hq : q=3*2^u+1)
    (hq5 : q%5=2 ∨ q%5=3) (hc : certOdd110 m p=true) (a b : ℕ) :
    testOdd110 (u%m) (a%m) (b%m) p =
    goodOdd110 (q%p) (q^(a+1)%p) (q^(b+1)%p) p := by
  simp only [certOdd110,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨hp,h2⟩,hr⟩ := hc
  have h2' : 2^m ≡ 1 [MOD p] := h2
  have hu : (3*2^(u%m)+1)%p=q%p := by
    have hh := (h2'.pow (u/m)).mul_left (2^(u%m))
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at hh
    rw [hq]
    exact (hh.symm.mul_left 3).add_right 1
  have he : (q%p)^(m+1) ≡ q%p [MOD p] := by
    specialize hr (q%p) (Nat.mod_lt _ hp)
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hr
    rcases hr with (⟨rfl,h⟩|⟨rfl,h⟩)|h
    · omega
    · omega
    exact h
  have hs (c : ℕ) : (q%p)^(c%m+1)%p=q^(c+1)%p := by
    have hh := powOdd110 he (c%m) (c/m)
    rw [Nat.mod_add_div] at hh
    rw [Nat.pow_mod q]
    exact hh.symm
  unfold testOdd110
  rw [hu]
  dsimp only
  rw [hs,hs]

theorem branchOdd110 {q u a b : ℕ} (hq : q=3*2^u+1) (hq5 : q%5=2 ∨ q%5=3)
    {l : List (ℕ × List ℕ)} {m : ℕ} (hcert : fullCertOdd110 l m=true)
    (hh : ∀ i ∈ l, ∀ p ∈ i.2, goodOdd110 (q%p) (q^(a+1)%p) (q^(b+1)%p) p=true) :
    treeOdd110 l m (u%m) (a%m) (b%m)=true := by
  induction l generalizing m with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨k,ps⟩ := h
    simp only [fullCertOdd110,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hcert
    obtain ⟨⟨hk,hp⟩,hc⟩ := hcert
    rw [treeOdd110]
    refine List.any_eq_true.mpr ⟨u/m%k,List.mem_range.mpr (Nat.mod_lt _ hk),?_⟩
    refine List.any_eq_true.mpr ⟨a/m%k,List.mem_range.mpr (Nat.mod_lt _ hk),?_⟩
    refine List.any_eq_true.mpr ⟨b/m%k,List.mem_range.mpr (Nat.mod_lt _ hk),?_⟩
    dsimp only
    rw [←Nat.mod_mul,←Nat.mod_mul,←Nat.mod_mul,Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr ?_,ih hc (fun i hi => hh i (List.mem_cons_of_mem _ hi))⟩
    intro p hpp
    rw [periodicOdd110 hq hq5 (hp p hpp)]
    exact hh _ (List.mem_cons_self ..) p hpp
end Stage110
