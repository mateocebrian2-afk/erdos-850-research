import Sparse119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- The same exponent data that would obstruct the auxiliary search
would also have to evade every sparse first-digit pattern. -/
def residual119 {u v : ℕ} (f : triple116 u v) :=
  ∃ (S : primes118) (c d : values118) (E : ℕ → exps118) (z : ℕ),
    seedProfile118 f S c d E z ∧ ¬sparse119 S E ∧
    (∀ p k : ℕ, p.Prime → curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k))) ∧
    let a := fun i => c i*d i
    family118 u v S a ∧ ∀ L : ℕ, 0<L → strideDescent119 u v a∣L →
      localDescent119 u v S a E L ∧
      (∀ e, followsDescent119 S E L e → exactDescent119 u S a e →
        conicDescent119 u v S a e → match113 u v)

theorem residualIff119 {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f) (hr : rigidity119 u v) :
    survives118 f ↔ residual119 f := by
  have hp := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  constructor
  · intro H
    obtain ⟨S,c,d,E,z,h,he,hi,ha,hl,_⟩ := (survivor118 hu hv hc hne hf).mp H
    refine ⟨S,c,d,E,z,h,?_,he,ha,fun L hL hd => ⟨localBothDescent119 h he hL,
      fun _ hh h1 h2 => mainDescent119 hu hv hc hne h ha.1 hl hL hd hh h1 h2⟩⟩
    intro hs
    have H' := hr S (fun i => c i*d i) E (fun i =>
      Nat.mul_pos (h.1 i).1 (h.1 i).2.2.1.1) (fun i => (ha.1.1 i).2)
      h.2.2.1 ⟨_,hp,exterior119 h he⟩ hs
    obtain ⟨p,hp'⟩ := (ha.1.1 0).1
    obtain ⟨s,hS,he'⟩ := hi 1 0 (by decide) (by decide) p hp'
    obtain ⟨a,b,heq⟩ := H' 1 s hS
    obtain ⟨n,hn⟩ := he' 1 a b (by decide)
    exact hn (by rw [one_mul]; exact heq _ (pow_pos ((ha.1.1 0).2 p hp').pos n))
  rintro ⟨S,c,d,E,z,h,_,he,_⟩
  exact (mainProfile118 hu hv hp hf).mpr ⟨S,c,d,E,z,h,he⟩

theorem main119 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hr : rigidity119 u v) :
    (∃ W, obstruction118 u v W) ↔
      ¬∃ f : triple116 u v, anchors116 u v f ∧ residual119 f := by
  rw [←common118 hu hv hc hne]
  exact ⟨fun H ⟨f,hf,ha⟩ => H f hf ((residualIff119 hu hv hc hne hf hr).mpr ha),
    fun H f hf hs => H ⟨f,hf,(residualIff119 hu hv hc hne hf hr).mp hs⟩⟩

end Stage119
