import Binom85
import Relation85
namespace Stage85
open Matrix Real

/-- The diagonal minor at an arbitrary offset in the short-relation
    construction. The remaining inputs are the node height bound, an
    enumeration of the block, and nonzero column factors. -/
theorem shortMinor85 {p d M E T R K H S : ℕ} (h : Narrow85 p d M E T)
    {α β γ : ℤ} (hr : α*E + β*T = γ*M)
    (hH : H=1000*⌈log d⌉₊) (hs : S=if α=0 then E else T)
    (hpos : 0 < max α.natAbs β.natAbs) (hb : max α.natAbs β.natAbs ≤ H)
    (B : ℕ) (e : Fin K ≃ Fin R × Fin (200*H))
    (ht : ∀ (r : Fin R) (v : Fin (200*H)), M*r.val+S*(B+v.val)<p)
    (f : Fin K → ZMod p) (hf : ∀ i, f i≠0) :
    let v := fun j => M*(e j).1.val+S*(B+(e j).2.val)
    (Matrix.of fun i j : Fin K => f j * (Nat.choose (v j) i : ZMod p)).det ≠ 0 := by
  dsimp only
  apply unitMinor85 h.hp _ _ f hf
  have hh : Nat.gcd M S * (200*H) < M := by
    rw [hs]
    exact (Nat.mul_le_mul_right (200*H) (relationGcd85 h hr hpos hb)).trans_lt
      (by rw [show 3*H*(200*H)=600*H^2 by ring,hH]; exact relationScale85 h)
  exact (blockNodesMod85 B hh ht).comp e.injective

/-- The initial two-coordinate grid at the actual depth V. -/
theorem planeNodes85 {p d M E T I V : ℕ} (h : Narrow85 p d M E T)
    (hV : V=100000*⌈log d⌉₊^2)
    (hx : ∀ (r : Fin I) (v : Fin V), M*r.val+E*v.val<p)
    (hy : ∀ (s : Fin I) (v : Fin V), M*s.val+T*v.val<p) :
    Function.Injective (fun x : Fin I × Fin I × Fin V =>
      ((↑(M*x.1.val+E*x.2.2.val) : ZMod p), (↑(M*x.2.1.val+T*x.2.2.val) : ZMod p))) := by
  apply nodesMod85 (gcd85 h) _ hx hy
  have hh := relationScale85 h
  rw [mul_pow] at hh
  rw [hV]
  omega

end Stage85
#print axioms Stage85.shortMinor85
#print axioms Stage85.planeNodes85
