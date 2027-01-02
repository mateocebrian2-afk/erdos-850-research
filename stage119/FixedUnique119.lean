import CongruentUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem locateUnique119 {u v : ℕ} (X : FamilyUnique119 u v)
    (hP : 0<pool114 u v) (i : Fin 3) {q : ℕ} (hq : q ∈ X.S i) :
    q ∈ (pool114 u v).primeFactors := by
  obtain ⟨hp,hb,_⟩ := (X.seed.1 i).2.2.2.2 q hq
  exact Nat.mem_primeFactors.mpr ⟨hp,hb.trans (baseDvd114 _ _ _),hP.ne'⟩

/-- An irrational coordinate cannot move away from its oriented row. -/
theorem followUnique119 {u v p r : ℕ} {X Y : FamilyUnique119 u v} {i j : Fin 3}
    (hP : 0<pool114 u v) (hs : sameUnique119 X Y i j)
    (hp : 0<p) (hr : r ∈ X.S i) (hi : irrational118 p (fun L => X.E L i r)) :
    r ∈ Y.S j := by
  by_contra hn
  obtain ⟨n,h⟩ := hi 1 ((Y.c j*Y.d j).factorization r)
    ((X.c i*X.d i).factorization r) (by decide)
  have he := hs _ (pow_pos hp n) r (locateUnique119 X hP i hr)
  unfold sigUnique119 at he
  rw [if_pos hr,if_neg hn,add_zero,add_comm] at he
  apply h
  rw [one_mul]
  exact he

theorem fixedUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hh : centerUnique119 X Y W)
    (hs : ∀ q ∈ X.S 0, q ∉ Y.S 2)
    {Z : ℕ → ℕ} (he : periodicData118 (u:=u) (v:=v) X.S X.c X.d Z X.E) :
    ∀ i : Fin 3, sameUnique119 X Y i i := by
  have hdir : sameUnique119 X Y 0 0 ∧ sameUnique119 X Y 2 2 := by
    rcases orientUnique119 hd hw hh with h|h
    · exact h
    obtain ⟨_,_,_,hp,hq⟩ := X.seed.1 2
    have hpp := (hq _ hp).1
    obtain ⟨r,hr,hi⟩ := irrationalRow118 (i:=0) hv hc hne hP he X.seed.2.1
      hpp hp (by decide) (by decide)
    exact (hs r hr (followUnique119 hP h.1 hpp.pos hr hi)).elim
  intro i
  fin_cases i
  · exact hdir.1
  · exact centralUnique119 hd hw hh
  exact hdir.2

/-- The center at almost all first-power primes forces all three
values at every modulus for a fixed choice of the growing supports.
The two sets of finite factors are allowed to differ. -/
theorem allUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hh : centerUnique119 X Y W) (hs : X.S=Y.S)
    {Z : ℕ → ℕ} (he : periodicData118 (u:=u) (v:=v) X.S X.c X.d Z X.E) :
    ∀ M : ℕ, 0<M → ∀ i : Fin 3, valUnique119 X M i ≡ valUnique119 Y M i [MOD M] := by
  have hs' (q : ℕ) (hq : q∈X.S 0) : q ∉ Y.S 2 := by
    rw [←hs]
    intro hq'
    exact (by decide : (0:Fin 3) ≠ 2) (X.seed.2.1 0 2 q
      ((X.seed.1 0).2.2.2.2 _ hq).1 (Or.inl hq) (Or.inl hq'))
  intro M hm i
  apply agreeUnique119 hP (fixedUnique119 hv hc hne hP hd hw hh hs' he i) M hm
  intro q _
  rw [hs]

end Stage119
