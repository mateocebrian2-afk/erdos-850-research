import ChoiceAnchor117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

/-- For any reference witness at depth 2h, one of at most four patterns
of residues modulo the h-th powers of the anchors works at every modulus.
The second bit has no effect unless 3 is an endpoint anchor. -/
theorem fourAnchor117 {u v h z : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f) (hh : 0<h)
    (hz : witnessAnchor117 f ((pool114 u v)^(2*h)) z)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) :
    ∃ b : Bool × Bool, ∀ M : ℕ, 0<M → pool114 u v∣M →
      ∃ w : ℕ, witnessAnchor117 f M w ∧ profileAnchor117 f h z w b.1 b.2 := by
  classical
  by_contra! hbad
  choose m hm using hbad
  let P := pool114 u v
  let N := P^(2*h)*∏ b, m b
  have hp0 : 0<P := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  have hn : 0<N := Nat.mul_pos (pow_pos hp0 _) (Finset.prod_pos (fun b _ => (hm b).1))
  have hd : P^(2*h)∣N := dvd_mul_right _ _
  obtain ⟨w,hw⟩ := H N hn ((dvd_pow_self _ (by omega : 2*h≠0)).trans hd)
  obtain ⟨b,hb⟩ := choiceAnchor117 hv hc hf hh (dvd_refl _) hd hz hw
  have hm' : m b∣N := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ b)) _
  exact (hm b).2.2 w ⟨down116 (hm b).1 (hm b).2.1 hm' hn hw.1,
    fun i e he => hw.2 i e (he.trans hm')⟩ hb

end Stage117
