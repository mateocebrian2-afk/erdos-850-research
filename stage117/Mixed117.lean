import Adjoin117
import Decision117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- The extra rigidity precision is needed only on the internal primes. -/
theorem mixed117 {u v W b : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) (hb : valid117 u v (pool114 u v*W) b) :
    let P := pool114 u v
    complete117 u v (P*W) ↔
      ∃ z : ℕ, layer114 u v (P^bound117 u v P b * W^(4*b)) z := by
  intro P
  have hp0 := (poolSize114 hu hv hne).1
  have hp : 0<P := lt_of_lt_of_le (by decide : 0<2) hp0
  let k := bound117 u v P b
  have h4 : 0<4*b := Nat.mul_pos (by decide) hb.2.1
  have hk : 4*b≤k := le_max_left _ _
  have hn := Nat.mul_pos (pow_pos hp k) (pow_pos hw (4*b))
  have hd : P∣P^(4*b) := dvd_pow_self _ h4.ne'
  have dd : P^(4*b)∣P^k := pow_dvd_pow _ hk
  constructor
  · intro H
    apply H _ ⟨hn,?_⟩ (dvd_mul_of_dvd_left (hd.trans dd) _)
    intro q hq h
    exact (hq.dvd_mul.mp h).elim
      (fun hh => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow hh) _)
      (fun hh => dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow hh) _)
  rintro ⟨z,hz⟩
  rcases branch116 hu hv hc hne hp (dvd_refl _) (pow_pos hp (4*b)) hn
      (show precision116 u v (P^(4*b))+2≤k from le_max_right _ _)
      (dvd_mul_right _ _) (dvd_mul_of_dvd_left dd _) hz with ht|ht
  · obtain ⟨_,_,hx⟩ := ht
    intro N hs hN
    obtain ⟨w,_,hw'⟩ := (allDepth114 hu hv hc (recover114 hu hv hc hne hx)).2 _ hs.1 hN
    exact ⟨w,hw'⟩
  apply (decision117 hu hv hc hne hw hco hb).mpr
  right
  change ∃ f : triple116 u v, anchors116 u v f ∧ rooted116 u v f ((P*W)^(4*b))
  rw [mul_pow]
  apply anchorsAt116 (Nat.mul_pos (pow_pos hp _) (pow_pos hw _)) (dvd_mul_of_dvd_left hd _)
    (down116 (Nat.mul_pos (pow_pos hp _) (pow_pos hw _)) (dvd_mul_of_dvd_left hd _) (Nat.mul_dvd_mul dd (dvd_refl _)) hn hz)
  intro i hi
  obtain ⟨q,hq,hqb,hqs⟩ := ht i hi
  refine ⟨q,hq,hqb,cancelFull117 (Nat.mul_pos (pow_pos hp _) (pow_pos hw _)) hq ?_⟩
  intro a ha
  have hqw := hco.of_dvd_left (hqb.trans (baseDvd114 _ _ _))
  have hqa := ((hqw.pow_left a).pow_right (4*b)).dvd_of_dvd_mul_right ha
  apply dvd_trans _ (Nat.gcd_dvd_left (target114 z u v i) (P^(4*b)))
  apply (hqs.pow_left a).dvd_of_dvd_mul_right
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem regularTest117 {u v A p b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hb : valid117 u v (A*p) b) (hf : anchors116 u v f) (hr : regular117 f A p) :
    persists117 f (A*p) ↔ rooted116 u v f (A^(4*b)*p) := by
  have hh := Nat.mul_pos (by decide : 0<4) hb.2.1
  constructor
  · intro H
    apply H _ ⟨Nat.mul_pos (pow_pos hA _) hp.pos,?_⟩
      (dvd_mul_of_dvd_left (hd.trans (dvd_pow_self _ hh.ne')) _)
    intro q hq h
    exact (hq.dvd_mul.mp h).elim
      (fun hh => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow hh) _) (fun hh => dvd_mul_of_dvd_right hh _)
  intro h
  apply (finiteRoot117 hu hv hc hne (Nat.mul_pos hA hp.pos)
    (hd.trans (dvd_mul_right _ _)) hb hf).mp
  rw [mul_pow]
  exact regularLift117 hA hd hp hpA hh hf hr h _

end Stage117
