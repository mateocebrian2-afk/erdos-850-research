import Assemble86
import Bases86
import TwoParams86

namespace Stage86
open Stage85 Matrix Finset Real
noncomputable section
set_option maxHeartbeats 1800000
variable {p d M E T h H W R V K N J : ℕ}

def lineLevel86 (q : Fin K ≃ Fin R × Fin (200*H)) (k : Fin W) (j : Fin K) : ℕ :=
  200*H*k.val + (q j).2.val

def lineNode86 (B : Bases86 p M E T H) (q : Fin K ≃ Fin R × Fin (200*H))
    (k : Fin W) (j : Fin K) : ℕ :=
  M*(q j).1.val+B.S*lineLevel86 q k j

def lineNum86 (B : Bases86 p M E T H) (q : Fin K ≃ Fin R × Fin (200*H))
    (k : Fin W) (j : Fin K) : ℕ :=
  B.yn^(q j).1.val*B.xn^lineLevel86 q k j

def lineDen86 (B : Bases86 p M E T H) (q : Fin K ≃ Fin R × Fin (200*H))
    (k : Fin W) (j : Fin K) : ℕ :=
  B.yd^(q j).1.val*B.xd^lineLevel86 q k j

def lineC86 (B : Bases86 p M E T H) (q : Fin K ≃ Fin R × Fin (200*H))
    (e : Fin N ≃ Fin W × Fin K) : Matrix (Fin N) (Fin N) ℤ :=
  powers86 p e (fun k j => B.j*lineLevel86 q k j)
    (lineNum86 B q) (lineDen86 B q)
    (fun k => Matrix.of fun i j => (lineNode86 B q k j).choose i.val)

theorem lineHeight86 (P : TwoParams86 p d M h H W R V K N J)
    (k : Fin W) (v : Fin (200*H)) : 200*H*k.val+v.val < V := by
  calc
    _ < 200*H*(k.val+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    _ ≤ 200*H*W := Nat.mul_le_mul_left _ k.isLt
    _ = V := by rw [P.hv,Nat.mul_comm W]

/-- At the prescribed node spacing, each diagonal block is a binomial
    Vandermonde matrix up to nonzero powers of the numerator and denominator. -/
theorem lineLayers86 (G : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
    (P : TwoParams86 p d M h H W R V K N J) (B : Bases86 p M E T H)
    (q : Fin K ≃ Fin R × Fin (200*H)) (e : Fin N ≃ Fin W × Fin K) :
    Nonempty (Layers85 p (lineC86 B q e)) := by
  letI : Fact p.Prime := ⟨G.hp⟩
  have hS : (B.S:ℝ) ≤ 1.46*M*log p :=
    B.hS.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right B.hc' (Nat.cast_nonneg _)) (by linarith only [G.hpL]))
  have hgap : Nat.gcd M B.S * (200*H)<M := by
    apply (Nat.mul_le_mul_right (200*H) B.hg).trans_lt
    rw [show 3*H*(200*H)=600*H^2 by ring,P.hH,hh]
    exact relationScale85 G
  apply powerLayers86 G.hp e (B.j*(200*H))
  · intro k j
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · intro k j
    rw [mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ B.hj
    unfold lineLevel86
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_lt_add_left (q j).2.isLt _
  · intro k j
    unfold lineNum86
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ B.hyn) (pow_ne_zero _ B.hxn)
  · intro k j
    unfold lineDen86
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ B.hyd) (pow_ne_zero _ B.hxd)
  · intro k
    have hu (r : Fin R) (v : Fin (200*H)) :
        M*r.val + B.S*(200*H*k.val+v.val)<p :=
      P.nodes hS r.isLt (lineHeight86 P k v)
    exact binom85 G.hp (lineNode86 B q k) ((blockNodesMod85 _ hgap hu).comp q.injective)

end
end Stage86
#print axioms Stage86.lineHeight86
#print axioms Stage86.lineLayers86
