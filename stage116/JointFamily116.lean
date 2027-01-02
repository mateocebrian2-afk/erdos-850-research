import SignFamily116

/-! No bound on the denominator, the number of primes in E,
or the number of different quadratic characters used. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2400000

def fitsFamily116 (u v : ℕ) (Q : ℕ → Prop) : Prop :=
  ∃ s : ℕ, 2<s ∧ s∣u ∧
    ∀ p : ℕ, p.Prime → p∣v ∨ Q p → agreeFamily116 s p

def coverFamily116 (u v : ℕ) : Prop :=
  fitsFamily116 u v (fun p => p∣u-v+(v-u)) ∧
  ∀ l : ℕ, l.Prime → l∣2*u+v →
    fitsFamily116 u v (fun p => p∣2*u+v ∧ p≠l)

theorem layerFamily116 {u v M x : ℕ} (hv : 0<v) (h3 : ¬3∣2*u)
    (h : coverFamily116 u v) (hM : 0<M) (hd : pool114 u v∣M) (hm : 3∣M) :
    ¬ layer114 u v M x := by
  intro hl
  obtain ⟨⟨_,hs,hsu,hh⟩,hp⟩ := h
  apply h3
  apply omitFamily116 hv hM hd hm hl (signFamily116 hv hs hsu hh)
  intro l hl' hd'
  obtain ⟨_,hs',hsu',hh'⟩ := hp l hl' hd'
  exact signFamily116 hv hs' hsu' hh'

theorem jointFamily116 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (h3 : ¬3∣2*u) (h : coverFamily116 u v) :
    ¬ match113 u v := by
  obtain ⟨⟨_,hs,hsu,hh⟩,hp⟩ := h
  apply excludeFamily116 hu hv hc (by decide : 0<3) h3 (signFamily116 hv hs hsu hh)
  intro l hl' hd'
  obtain ⟨_,hs',hsu',hh'⟩ := hp l hl' hd'
  exact signFamily116 hv hs' hsu' hh'

theorem threeFamily116 {u v r : ℕ} (hu : 1885∣u)
    (hd : ∀ p : ℕ, p.Prime → p∣u-v+(v-u) → agreeFamily116 5 p)
    (hv : ∀ p : ℕ, p.Prime → p∣v →
      agreeFamily116 5 p ∧ agreeFamily116 13 p ∧ agreeFamily116 29 p)
    (he : ∀ p : ℕ, p.Prime → p∣2*u+v → p=11 ∨ p=17 ∨ p=r)
    (hr : agreeFamily116 5 r ∧ agreeFamily116 13 r) : coverFamily116 u v := by
  have h5 := (show 5∣1885 by decide).trans hu
  have h13 := (show 13∣1885 by decide).trans hu
  have h29 := (show 29∣1885 by decide).trans hu
  refine ⟨⟨5,by decide,h5,?_⟩,?_⟩
  · intro p hp h
    exact h.elim (fun h' => (hv p hp h').1) (hd p hp)
  intro l hl he'
  rcases he l hl he' with rfl|rfl|rfl
  · refine ⟨5,by decide,h5,?_⟩
    rintro p hp (h|⟨h,hh⟩)
    · exact (hv p hp h).1
    rcases (he p hp h).resolve_left hh with rfl|rfl
    · exact (by unfold agreeFamily116;decide)
    exact hr.1
  · refine ⟨13,by decide,h13,?_⟩
    rintro p hp (h|⟨h,hh⟩)
    · exact (hv p hp h).2.1
    rcases he p hp h with h'|h'|h'
    · rw [h'];unfold agreeFamily116;decide
    · exact (hh h').elim
    exact h'.symm ▸ hr.2
  refine ⟨29,by decide,h29,?_⟩
  rintro p hp (h|⟨h,hh⟩)
  · exact (hv p hp h).2.2
  rcases he p hp h with h'|h'|h'
  · rw [h'];unfold agreeFamily116;decide
  · rw [h'];unfold agreeFamily116;decide
  exact (hh h').elim

end Stage116
