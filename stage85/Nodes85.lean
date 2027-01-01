import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace Stage85

private theorem deltaDvd85 {M S r r' v v' : ℕ}
    (h : M*r + S*v = M*r' + S*v') : M ∣ S*(v-v') := by
  have he : S*v ≡ S*v' [MOD M] :=
    (Nat.ModEq.self_mul_add (a:=r) (b:=S*v)).symm.trans
      (h ▸ (Nat.ModEq.self_mul_add (a:=r') (b:=S*v')))
  rw [Nat.mul_sub]
  rcases le_total (S*v') (S*v) with h'|h'
  · exact (Nat.modEq_iff_dvd' h').mp he.symm
  · rw [Nat.sub_eq_zero_of_le h']
    exact dvd_zero _

private theorem smallDelta85 {M S Δ W : ℕ} (hm : Nat.gcd M S * W < M)
    (hd : M ∣ S*Δ) (hs : Δ<W) : Δ=0 := by
  have hM : 0<M := by omega
  have h : M ∣ Nat.gcd M S * Δ := by
    rw [←Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right M Δ) hd
  by_contra hn
  have hl := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left S hM)
    (Nat.pos_of_ne_zero hn)) h
  exact hm.not_ge (hl.trans (Nat.mul_le_mul_left _ hs.le))

/-- The two projected coordinates recover the whole node. The bounds on
    r and s can be arbitrary. The layer index v ranges from 0 to V−1. -/
theorem nodePair85 {M E T V r s v r' s' v' : ℕ}
    (hg : Nat.gcd M (Nat.gcd E T) ≤ 3) (hm : 3*V < M)
    (hv : v<V) (hv' : v'<V)
    (h₁ : M*r+E*v = M*r'+E*v') (h₂ : M*s+T*v = M*s'+T*v') :
    r=r' ∧ s=s' ∧ v=v' := by
  have hg' := (Nat.mul_le_mul_right V hg).trans_lt hm
  have hd {u w : ℕ} (he : M∣E*(u-w)) (ht : M∣T*(u-w)) (hu : u<V) : u≤w := by
    have hh := Nat.dvd_gcd he ht
    rw [Nat.gcd_mul_right] at hh
    exact Nat.sub_eq_zero_iff_le.mp (smallDelta85 hg' hh (by omega))
  have he := Nat.le_antisymm (hd (deltaDvd85 h₁) (deltaDvd85 h₂) hv)
    (hd (deltaDvd85 h₁.symm) (deltaDvd85 h₂.symm) hv')
  subst v'
  have hM : 0<M := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel h₁),
    Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel h₂),rfl⟩

/-- On any common block [B,B+J₀), the one-dimensional projected node
    determines the pair (r,v). The offset B is unrestricted. -/
theorem nodeBlock85 {M S J₀ B r r' v v' : ℕ}
    (hm : Nat.gcd M S * J₀ < M) (hv : B≤v) (hu : v<B+J₀)
    (hv' : B≤v') (hu' : v'<B+J₀)
    (h : M*r+S*v = M*r'+S*v') : r=r' ∧ v=v' := by
  have h₁ := smallDelta85 hm (deltaDvd85 h) (by omega)
  have h₂ := smallDelta85 hm (deltaDvd85 h.symm) (by omega)
  have he : v=v' := by omega
  subst v'
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0<M) (Nat.add_right_cancel h), rfl⟩

/-- Ordinary rectangular grid, with arbitrary positive or zero side sizes. -/
theorem nodes85 {R S V M E T : ℕ}
    (hg : Nat.gcd M (Nat.gcd E T) ≤ 3) (hm : 3*V < M) :
    Function.Injective (fun x : Fin R × Fin S × Fin V =>
      (M*x.1.val+E*x.2.2.val, M*x.2.1.val+T*x.2.2.val)) := by
  rintro ⟨r,s,v⟩ ⟨r',s',v'⟩ h
  obtain ⟨hr,hs,hv⟩ := nodePair85 (r:=r.val) (s:=s.val) (r':=r'.val) (s':=s'.val)
    hg hm v.isLt v'.isLt (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Prod.ext (Fin.ext hr) (Prod.ext (Fin.ext hs) (Fin.ext hv))

/-- A translated block in the one-dimensional projection. -/
theorem blockNodes85 {R J₀ M S : ℕ} (B : ℕ) (hm : Nat.gcd M S * J₀ < M) :
    Function.Injective (fun x : Fin R × Fin J₀ => M*x.1.val+S*(B+x.2.val)) := by
  rintro ⟨r,v⟩ ⟨r',v'⟩ h
  have hv := v.isLt
  have hv' := v'.isLt
  obtain ⟨hr,he⟩ := nodeBlock85 (r:=r.val) (r':=r'.val) (B:=B)
    (v:=B+v.val) (v':=B+v'.val) hm (by omega) (by omega) (by omega) (by omega) h
  exact Prod.ext (Fin.ext hr) (Fin.ext (Nat.add_left_cancel he))

private theorem recoverNat85 {p x y : ℕ} (hx : x<p) (hy : y<p)
    (h : (x:ZMod p) = (y:ZMod p)) : x=y :=
  ((ZMod.natCast_eq_natCast_iff x y p).mp h).eq_of_lt_of_lt hx hy

/-- A modulus larger than all coordinates preserves the full node grid. -/
theorem nodesMod85 {R S V M E T p : ℕ}
    (hg : Nat.gcd M (Nat.gcd E T) ≤ 3) (hm : 3*V < M)
    (h₁ : ∀ (r : Fin R) (v : Fin V), M*r.val+E*v.val < p)
    (h₂ : ∀ (s : Fin S) (v : Fin V), M*s.val+T*v.val < p) :
    Function.Injective (fun x : Fin R × Fin S × Fin V =>
      ((↑(M*x.1.val+E*x.2.2.val) : ZMod p), (↑(M*x.2.1.val+T*x.2.2.val) : ZMod p))) := by
  intro x y h
  exact nodes85 hg hm (Prod.ext
    (recoverNat85 (h₁ x.1 x.2.2) (h₁ y.1 y.2.2) (congrArg Prod.fst h))
    (recoverNat85 (h₂ x.2.1 x.2.2) (h₂ y.2.1 y.2.2) (congrArg Prod.snd h)))

/-- Reduction modulo p also preserves injectivity within a translated block. -/
theorem blockNodesMod85 {R J₀ M S p : ℕ} (B : ℕ) (hm : Nat.gcd M S * J₀ < M)
    (hp : ∀ (r : Fin R) (v : Fin J₀), M*r.val+S*(B+v.val)<p) :
    Function.Injective (fun x : Fin R × Fin J₀ =>
      (↑(M*x.1.val+S*(B+x.2.val)) : ZMod p)) := by
  intro x y h
  exact blockNodes85 B hm (recoverNat85 (hp x.1 x.2) (hp y.1 y.2) h)

end Stage85
#print axioms Stage85.nodePair85
#print axioms Stage85.nodeBlock85
#print axioms Stage85.nodes85
#print axioms Stage85.blockNodes85
#print axioms Stage85.nodesMod85
#print axioms Stage85.blockNodesMod85
