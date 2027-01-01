import Assemble86
import Minor86

namespace Stage86
open Stage85 Matrix Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {W n K p : ℕ}

def planeB86 (x y : Fin W → Row86 K → ℕ) (k : Fin W) :
    Matrix (Row86 K) (Row86 K) ℕ :=
  Matrix.of fun i j => (x k j).choose i.r * (y k j).choose i.s

def planeC86 (p : ℕ) (e : Fin n ≃ Fin W × Row86 K)
    (r s v x y : Fin W → Row86 K → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  powers86 p e v (fun k j => 2^r k j * 3^s k j) (fun _ _ => 1) (planeB86 x y)

theorem planeLayers86 (hp : p.Prime) (hp3 : 3 < p) (e : Fin n ≃ Fin W × Row86 K)
    (H : ℕ) (r s v x y : Fin W → Row86 K → ℕ)
    (hlo : ∀ k j, H*k.val ≤ v k j)
    (hhi : ∀ k j, v k j < H*(k.val+1))
    (hB : ∀ k, (Matrix.of fun i j : Row86 K =>
      ((x k j).choose i.r : ZMod p) * ((y k j).choose i.s : ZMod p)).det ≠ 0) :
    Nonempty (Layers85 p (planeC86 p e r s v x y)) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply powerLayers86 hp e H _ _ _ _ hlo hhi
  · intro k j
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    have hn (a : ℕ) (h : 0 < a) (hlt : a < p) : (a:ZMod p) ≠ 0 :=
      fun h0 => Nat.not_dvd_of_pos_of_lt h hlt ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    exact mul_ne_zero (pow_ne_zero _ (hn 2 (by decide) (by omega)))
      (pow_ne_zero _ (hn 3 (by decide) hp3))
  · simp
  · intro k
    convert hB k using 2
    ext i j : 1
    simp [planeB86]

end
end Stage86
#print axioms Stage86.planeLayers86
