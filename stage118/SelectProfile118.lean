import Main117

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

/-- Select one of the finite values of a bounded sequence. -/
theorem finiteProfile118 {l : Ultrafilter ℕ} {a : ℕ → ℕ} {b : ℕ}
    (h : ∀ᶠ n in (l : Filter ℕ), a n ≤ b) :
    ∃ c : ℕ, ∀ᶠ n in (l : Filter ℕ), a n = c := by
  by_contra hbad
  have bad (i : ℕ) : ¬∀ᶠ n in (l : Filter ℕ), a n = i := fun hi => hbad ⟨i,hi⟩
  have hn : ∀ᶠ n in (l : Filter ℕ), ∀ i ∈ Finset.range (b+1), a n ≠ i := by
    apply (eventually_all_finset _).mpr
    intro i _
    exact Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (bad i))
  obtain ⟨n,he,hr⟩ := (h.and hn).exists
  exact hr _ (Finset.mem_range.mpr (Nat.lt_succ_of_le he)) rfl

/-- Select a constant valuation, or require arbitrarily high valuation. -/
theorem selectProfile118 {l : Ultrafilter ℕ} (a : ℕ → ℕ) :
    (∃ c : ℕ, ∀ᶠ n in (l : Filter ℕ), a n = c) ∨
    ∀ k : ℕ, ∀ᶠ n in (l : Filter ℕ), k ≤ a n := by
  by_cases h : ∀ k : ℕ, ∀ᶠ n in (l : Filter ℕ), k ≤ a n
  · exact Or.inr h
  have h := not_forall.mp h
  obtain ⟨k,hk⟩ := h
  apply Or.inl
  have he : ∀ᶠ n in (l : Filter ℕ), ¬ k ≤ a n :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hk)
  exact finiteProfile118 (b:=k) (he.mono (fun _ hn => le_of_not_ge hn))

def risesProfile118 (l : Ultrafilter ℕ) (a : ℕ → ℕ) (p : ℕ) :=
  ∀ k : ℕ, ∀ᶠ n in (l : Filter ℕ), k ≤ (a n).factorization p

theorem factProfile118 {l : Ultrafilter ℕ} (a : ℕ → ℕ) (P : ℕ) :
    ∃ e : ℕ → ℕ, (∀ p : ℕ, risesProfile118 l a p → e p = 0) ∧
      ∀ᶠ n in (l : Filter ℕ), ∀ p ∈ P.primeFactors, ¬risesProfile118 l a p →
        (a n).factorization p = e p := by
  classical
  have H (p : ℕ) : ∃ c : ℕ, (risesProfile118 l a p → c=0) ∧
      ∀ᶠ n in (l : Filter ℕ), ¬risesProfile118 l a p → (a n).factorization p = c := by
    by_cases h : risesProfile118 l a p
    · exact ⟨0,fun _ => rfl,Eventually.of_forall (fun _ hn => (hn h).elim)⟩
    obtain ⟨c,hc⟩ := (selectProfile118 (l:=l) (fun n => (a n).factorization p)).resolve_right h
    exact ⟨c,fun hh => (h hh).elim,hc.mono (fun _ hh _ => hh)⟩
  choose e he using H
  exact ⟨e,fun p => (he p).1,(eventually_all_finset _).mpr (fun p _ => (he p).2)⟩

end Stage118
