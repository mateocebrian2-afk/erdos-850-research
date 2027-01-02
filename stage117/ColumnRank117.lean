import SupportRank117
import LinearRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

/-- Additive characters of multiplicative residues are needed only on
numbers supported on s. Off that support they only need periodicity. -/
def charRank117 {A : Type*} [AddCommGroup A] (s m : ℕ) (χ : ℕ → A) :=
  χ 1=0 ∧
  (∀ a b : ℕ, supported114 s a → supported114 s b → χ (a*b)=χ a+χ b) ∧
  (∀ a b : ℕ, a ≡ b [MOD m] → χ a=χ b)

def axisRank117 {A : Type*} [Zero A] (i : Fin 3) (a : A) (j : Fin 3) :=
  if j=i then a else 0

def columnRank117 {A B : Type*} [Zero A] [Zero B] (z u v : ℕ) (α : ℕ → A) (β : ℕ → B)
    (p : ↥(primesRank117 z u v)) : (Fin 3 → A) × (Fin 3 → B) :=
  (fun i => if p.val∣labelRank117 z u v i then α p.val else 0,
   fun i => if p.val∣labelRank117 z u v i then β p.val else 0)

def recordsRank117 {A : Type*} (w u v : ℕ) (χ : ℕ → A) (i : Fin 3) :=
  χ (target114 w u v i.val)

private theorem addAxisRank117 {V : Type*} [AddCommGroup V] (i : Fin 3) (a b : V) :
    axisRank117 i (a+b)=axisRank117 i a+axisRank117 i b := by
  funext j
  by_cases hj : j=i <;> simp [axisRank117,hj]

theorem columnHitRank117 {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {z u v s m n : ℕ} {α : ℕ → A} {β : ℕ → B}
    (hP : 0<pool114 u v) (hl : layer114 u v (pool114 u v) z)
    (ha : charRank117 (baseRank117 u v) s α) (hb : charRank117 (baseRank117 u v) m β)
    (i : Fin 3) (hn : supported114 (labelRank117 z u v i) n) :
    (axisRank117 i (α n),axisRank117 i (β n)) ∈
      Submodule.span K (Set.range (columnRank117 z u v α β)) := by
  obtain ⟨hsub,huniq⟩ := supportRank117 hP hl
  have aux {a : ℕ} (h : supported114 (labelRank117 z u v i) a) :
      supported114 (baseRank117 u v) a := by
    refine ⟨h.1,fun p hp h' => ?_⟩
    exact (Nat.mem_primeFactors.mp (hsub (huniq p hp i (h.2 _ hp h')).1)).2.1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · subst n
      rw [ha.1,hb.1,show axisRank117 i (0:A)=0 by funext j;simp [axisRank117],
        show axisRank117 i (0:B)=0 by funext j;simp [axisRank117]]
      exact Submodule.zero_mem _
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h
    have hk' : 0<k := Nat.pos_of_mul_pos_left (by rw [←hk];exact hn.1 : 0<p*k)
    have hlt : k<n := by rw [hk];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk')
    have hs : supported114 (labelRank117 z u v i) k :=
      ⟨hk',fun q hq hq' => hn.2 q hq (by rw [hk];exact dvd_mul_of_dvd_right hq' _)⟩
    have hp' := hn.2 p hp ⟨k,hk⟩
    have hs' : supported114 (labelRank117 z u v i) p := by
      refine ⟨hp.pos,fun q hq hd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
    obtain ⟨hmem,ht⟩ := huniq p hp i hp'
    have hc : (axisRank117 i (α p),axisRank117 i (β p)) ∈
        Submodule.span K (Set.range (columnRank117 z u v α β)) := by
      apply Submodule.subset_span
      refine ⟨⟨p,hmem⟩,?_⟩
      apply Prod.ext <;> funext j <;> simp only [columnRank117,axisRank117,ht]
    rw [hk,ha.2.1 _ _ (aux hs') (aux hs),hb.2.1 _ _ (aux hs') (aux hs)]
    rw [addAxisRank117,addAxisRank117]
    exact Submodule.add_mem _ hc (ih k hlt hs)

end Stage117

