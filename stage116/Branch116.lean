import Rigid116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def full116 (u v M z : ℕ) :=
  ∀ i : ℕ, i≤2 → ∃ q : ℕ, saturatedLift116 (base114 u v i) M (target114 z u v i) q

/-- The extra factors of N may include arbitrarily many auxiliary primes. -/
theorem branch116 {u v A k M N z : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hm : 0<M) (hn : 0<N)
    (hk : precision116 u v M+2≤k) (hak : A^k∣N) (hmn : M∣N)
    (hl : layer114 u v N z) :
    (∃ x : ℕ, x≤span116 u v M ∧ candidate114 u v x (precision116 u v M)) ∨
      full116 u v M z := by
  have hd' := hd.trans (dvd_pow_self A (show k≠0 by omega))
  obtain ⟨n,h⟩ := values116 hn (hd'.trans hak) hl
  have h' (i : ℕ) (hi : i≤2) : supported114 (base114 u v i) (n i) ∧
      n i ≡ target114 z u v i [MOD A^k] := ⟨(h i hi).1,(h i hi).2.of_dvd hak⟩
  by_cases he : ∃ i : ℕ, i≤2 ∧ n i≤M
  · obtain ⟨i,hi,hi'⟩ := he
    exact Or.inl (rigid116 hu hv hc hne ha hd hk
      (down116 (pow_pos ha k) hd' hak hn hl) h' hi hi')
  right
  intro i hi
  exact saturate116 hm (h i hi).1 ((h i hi).2.of_dvd hmn)
    (fun hdiv => he ⟨i,hi,Nat.le_of_dvd hm hdiv⟩)

theorem bounded116 {u v A : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hne : u≠v) (ha : 0<A) (hd : pool114 u v∣A) :
    match113 u v ↔ ∃ L : ℕ, ∀ k : ℕ, 0<k →
      ∃ z i n : ℕ, i≤2 ∧ layer114 u v (A^k) z ∧ n≤L ∧
        supported114 (base114 u v i) n ∧ n ≡ target114 z u v i [MOD A^k] := by
  constructor
  · rintro ⟨x,y,hx,hxy,hs,he⟩
    refine ⟨num112 x y 1,?_⟩
    intro k hk
    have hh := normalize114 hx hxy hs hu hv hc he (by decide : 1≤2)
    exact ⟨x,1,num112 x y 1,by decide,layer114_of_match hx hxy hs hu hv hc he
      (pow_pos ha k) (hd.trans (dvd_pow_self _ hk.ne')) Nat.ModEq.rfl,le_rfl,hh.2.2,
      by rw [hh.1]⟩
  rintro ⟨L,h⟩
  let k := precision116 u v L+2
  have hk : 0<k := Nat.succ_pos _
  obtain ⟨z,i,m,hi,hl,hml,hms,hme⟩ := h k hk
  obtain ⟨n,hn⟩ := values116 (pow_pos ha k) (hd.trans (dvd_pow_self _ hk.ne')) hl
  let f := fun j : ℕ => if j=i then m else n j
  have hf (j : ℕ) (hj : j≤2) : supported114 (base114 u v j) (f j) ∧
      f j ≡ target114 z u v j [MOD A^k] := by
    unfold f
    split_ifs with he
    · subst j;exact ⟨hms,hme⟩
    exact hn j hj
  obtain ⟨_,_,hres⟩ := rigid116 hu hv hc hne ha hd (le_refl k) hl hf hi
    (by simpa only [f,if_true] using hml : f i≤L)
  exact recover114 hu hv hc hne hres

end Stage116
