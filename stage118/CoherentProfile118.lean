import FixedProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

def compatibleProfile118 (r : ℕ → ℕ) :=
  (∀ M : ℕ, 0<M → r M < M) ∧
  ∀ M N : ℕ, 0<M → 0<N → M∣N → r N ≡ r M [MOD M]

theorem coherentProfile118 (l : Ultrafilter ℕ) (a : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, compatibleProfile118 r ∧
      ∀ M : ℕ, 0<M → ∀ᶠ n in (l : Filter ℕ), a n ≡ r M [MOD M] := by
  classical
  have H (M : ℕ) : ∃ t : ℕ, 0<M → t<M ∧
      ∀ᶠ n in (l : Filter ℕ), a n ≡ t [MOD M] := by
    by_cases hm : 0<M
    · obtain ⟨t,ht⟩ := finiteProfile118 (l:=l) (a:=fun n => a n % M)
        (b:=M) (Eventually.of_forall (fun n => (Nat.mod_lt (a n) hm).le))
      obtain ⟨n,hn⟩ := ht.exists
      have hlt : t<M := hn ▸ Nat.mod_lt (a n) hm
      refine ⟨t,fun _ => ⟨hlt,?_⟩⟩
      filter_upwards [ht] with n he
      exact show a n % M = t % M by rw [he,Nat.mod_eq_of_lt hlt]
    exact ⟨0,fun h => (hm h).elim⟩
  choose r hr using H
  refine ⟨r,⟨fun M hm => (hr M hm).1,?_⟩,fun M hm => (hr M hm).2⟩
  intro M N hm hn hd
  obtain ⟨n,he,he'⟩ := ((hr M hm).2.and (hr N hn).2).exists
  exact (he'.of_dvd hd).symm.trans he

def periodicData118 {u v : ℕ} (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ)
    (X : ℕ → ℕ) (E : ℕ → Fin 3 → ℕ → ℕ) :=
  compatibleProfile118 X ∧
  (∀ i : Fin 3, ∀ p : ℕ, compatibleProfile118 (fun L => E L i p)) ∧
  ∀ M L k : ℕ, 0<M → pool114 u v∣M → 0<L →
    ∃ z : ℕ, ∃ n : Fin 3 → ℕ, z ≡ X L [MOD L] ∧ layer114 u v M z ∧
      ∀ i : Fin 3, rowProfile118 u v i.val (S i) (c i) (d i) M k z (n i) ∧
        ∀ p ∈ S i, (n i).factorization p ≡ E L i p [MOD L]

theorem downProfile118 {u v i c d M N k h z r : ℕ} {S : Finset ℕ}
    (hmn : M∣N) (hk : k≤h) (hw : rowProfile118 u v i S c d N h z r) :
    rowProfile118 u v i S c d M k z r := by
  obtain ⟨hc,hr,hs,hh,hd,he,hp,ht⟩ := hw
  exact ⟨hc,hr,hs,fun p h => (pow_dvd_pow _ hk).trans (hh _ h),
    hd.of_dvd hmn,he.of_dvd hmn,fun p h e hen => hp p h e (hen.trans hmn),ht⟩

end Stage118
