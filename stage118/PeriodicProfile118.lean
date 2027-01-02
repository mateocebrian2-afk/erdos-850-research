import CoherentProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

theorem periodicProfile118 {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    (hP : 0<pool114 u v) (h : jointProfile118 f S c d) :
    ∃ X : ℕ → ℕ, ∃ E : ℕ → Fin 3 → ℕ → ℕ,
      periodicData118 (u:=u) (v:=v) S c d X E := by
  classical
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have ht : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let P := pool114 u v
  have hm (n : ℕ) : 0<P*n.factorial := Nat.mul_pos hP (Nat.factorial_pos n)
  choose z a ha using fun n => h.2 _ n (hm n) (dvd_mul_right _ _)
  obtain ⟨X,hX,hx⟩ := coherentProfile118 l z
  choose e he using fun (i : Fin 3) (p : ℕ) =>
    coherentProfile118 l (fun n => (a n i).factorization p)
  refine ⟨X,fun L i p => e i p L,hX,fun i p => (he i p).1,?_⟩
  intro M L k hm' hd hl
  have hh : ∀ᶠ n in (l : Filter ℕ), ∀ i : Fin 3, ∀ p ∈ S i,
      (a n i).factorization p ≡ e i p L [MOD L] := by
    exact eventually_all.mpr fun i => (eventually_all_finset _).mpr fun p _ => (he i p).2 L hl
  obtain ⟨n,hn,hzn,hk,hM⟩ := (hh.and ((hx L hl).and
    (((eventually_ge_atTop k).filter_mono ht).and (precisionProfile118 ht P hm')))).exists
  exact ⟨z n,a n,hzn,down116 hm' hd hM (hm n) (ha n).1,
    fun i => ⟨downProfile118 hM hk ((ha n).2 i),hn i⟩⟩

theorem globalProfile118 {u v : ℕ} {f : triple116 u v}
    (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f) :
    (∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) ↔
      ∃ (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ) (X : ℕ → ℕ) (E : ℕ → Fin 3 → ℕ → ℕ),
      apartProfile118 S d ∧ jointProfile118 f S c d ∧
      periodicData118 (u:=u) (v:=v) S c d X E := by
  constructor
  · intro H
    obtain ⟨S,c,d,hs,h⟩ := fixedProfile118 hv hP hf H
    obtain ⟨X,E,he⟩ := periodicProfile118 hP h
    exact ⟨S,c,d,X,E,hs,h,he⟩
  rintro ⟨_,_,_,_,_,_,h,_⟩
  exact returnProfile118 h

end Stage118
