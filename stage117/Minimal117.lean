import Adjoin117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- Every inclusion-minimal exterior obstruction must fail this local
condition at each regular prime, even if it originally required high powers. -/
theorem minimal117 {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f)
    (hbad : ∃ W : ℕ, 0<W ∧ ¬persists117 f (pool114 u v*W)) :
    ∃ W : ℕ, 0<W ∧ ¬persists117 f (pool114 u v*W) ∧
      ∀ p : ℕ, p.Prime → p∣W →
        let A := pool114 u v*(W/p)
        (¬p∣A) ∧ persists117 f A ∧
          (regular117 f A p → ¬fit117 f (A^(4*depth117 u v (A*p))) p) := by
  classical
  let W := Nat.find hbad
  have hw : 0<W ∧ ¬persists117 f (pool114 u v*W) := Nat.find_spec hbad
  refine ⟨W,hw.1,hw.2,?_⟩
  intro p hp hpw A
  have hp0 := (poolSize114 hu hv hne).1
  have hw' := Nat.div_pos (Nat.le_of_dvd hw.1 hpw) hp.pos
  have hA : 0<A := Nat.mul_pos (by omega) hw'
  have hd : pool114 u v∣A := dvd_mul_right _ _
  have he : A*p=pool114 u v*W := by unfold A;rw [mul_assoc,Nat.div_mul_cancel hpw]
  have hnot : ¬persists117 f (A*p) := by rw [he];exact hw.2
  have hy : persists117 f A := by
    by_contra hh
    exact (Nat.div_lt_self hw.1 hp.one_lt).not_ge (Nat.find_min' hbad ⟨hw',hh⟩)
  have hpa : ¬p∣A := by
    intro ht
    apply hnot
    intro N hs hn
    apply hy _ ⟨hs.1,?_⟩ hn
    intro q hq h
    exact (hq.dvd_mul.mp (hs.2 _ hq h)).elim id (fun e => e.trans ht)
  refine ⟨hpa,hy,?_⟩
  intro hr hfit
  exact hnot (adjoin117 hu hv hc hne hA hd hp hpa
    (depthSpec117 (Nat.mul_pos hA hp.pos) (hd.trans (dvd_mul_right _ _))) hf hr hy hfit)

end Stage117
