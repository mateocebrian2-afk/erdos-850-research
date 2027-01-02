import Regular117
import SurviveRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def persists117 {u v : ℕ} (f : triple116 u v) (A : ℕ) :=
  ∀ N : ℕ, supported114 A N → pool114 u v∣N → rooted116 u v f N

def fit117 {u v : ℕ} (f : triple116 u v) (M p : ℕ) :=
  ∀ a : Fin 3 → ℕ, (∀ i, ¬p∣a i) → ∃ x : ℕ, ∀ i : Fin 3, ∃ e : ℕ,
    a i * ((f i).val^(outside116 M (f i).val).totient)^e ≡ poly112 x u v i.val [MOD p]

theorem adjoin117 {u v A p b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hb : valid117 u v (A*p) b) (hf : anchors116 u v f) (hr : regular117 f A p)
    (h : persists117 f A) (hfit : fit117 f (A^(4*b)) p) :
    persists117 f (A*p) := by
  have hh := Nat.mul_pos (by decide : 0<4) hb.2.1
  have hd' := hd.trans (dvd_pow_self _ hh.ne')
  have hw := h (A^(4*b)) ⟨pow_pos hA _,fun _ hq hq' => hq.dvd_of_dvd_pow hq'⟩ hd'
  have hpM : ¬p∣A^(4*b) := fun h => hpA (hp.dvd_of_dvd_pow h)
  have hz := surviveRank117 hv (pow_pos hA _) hd' hp hpM hf hw hfit
  apply (finiteRoot117 hu hv hc hne (Nat.mul_pos hA hp.pos)
    (hd.trans (dvd_mul_right _ _)) hb hf).mp
  rw [mul_pow]
  exact regularLift117 hA hd hp hpA hh hf hr hz _

end Stage117
