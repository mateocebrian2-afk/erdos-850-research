import PairUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

def centerUnique119 {u v : ℕ} (X Y : FamilyUnique119 u v) (W : ℕ) :=
  ∀ p : ℕ, p.Prime → ¬p∣pool114 u v*W →
    valUnique119 X p 1 ≡ valUnique119 Y p 1 [MOD p]

theorem choiceUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) :
    sameUnique119 X Y 0 0 ∨ sameUnique119 X Y 0 2 := by
  by_contra! h
  obtain ⟨L,hl,hL⟩ := unequalUnique119 h.1
  obtain ⟨K,hk,hK⟩ := unequalUnique119 h.2
  have hn := Nat.mul_pos hl hk
  have hm := Nat.mul_pos (by decide : 0<2) hn
  obtain ⟨p,hp,hp',hpm,H⟩ := hd _ W hn hw _ _ _
    (hL _ hn (dvd_mul_right _ _) _ hm (dvd_mul_left _ _))
    (hK _ hn (dvd_mul_left _ _) _ hm (dvd_mul_left _ _))
  have ho : ¬p∣2 := fun hh =>
    hp' (dvd_mul_of_dvd_left (hh.trans (evenPool116 u v)) _)
  rw [←Nat.totient_prime hp] at hpm
  have hx := H _ _ _ (supportUnique119 X p 0) (supportUnique119 Y p 0) (supportUnique119 Y p 2)
    (fun q _ => sigValUnique119 X hp.pos hm hpm 0 q)
    (fun q _ => sigValUnique119 Y hp.pos hm hpm 0 q)
    (fun q _ => sigValUnique119 Y hp.pos hm hpm 2 q)
  rcases (pairUnique119 X Y hp ho (hc p hp hp')).2 with h|h
  · exact hx.1 h.1
  exact hx.2 h.1

def sumUnique119 {u v : ℕ} (X : FamilyUnique119 u v) (L q : ℕ) :=
  sigUnique119 X L 0 q + sigUnique119 X L 2 q

def prodUnique119 {u v : ℕ} (X : FamilyUnique119 u v) (p : ℕ) :=
  valUnique119 X p 0 * valUnique119 X p 2

theorem prodSupportUnique119 {u v : ℕ} (X : FamilyUnique119 u v) (p : ℕ) :
    supported114 (pool114 u v) (prodUnique119 X p) := by
  have h0 := supportUnique119 X p 0
  have h2 := supportUnique119 X p 2
  exact ⟨Nat.mul_pos h0.1 h2.1,fun q hq h =>
    (hq.dvd_mul.mp h).elim (h0.2 q hq) (h2.2 q hq)⟩

theorem prodSigUnique119 {u v L p : ℕ} (X : FamilyUnique119 u v) (hp : 0<p)
    (hl : 0<L) (hd : L∣p.totient) (q : ℕ) :
    (prodUnique119 X p).factorization q ≡ sumUnique119 X L q [MOD L] := by
  unfold prodUnique119
  rw [Nat.factorization_mul (supportUnique119 X p 0).1.ne' (supportUnique119 X p 2).1.ne',
    Finsupp.add_apply]
  exact (sigValUnique119 X hp hl hd 0 q).add (sigValUnique119 X hp hl hd 2 q)

end Stage119
