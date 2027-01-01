import SyncHeight98

/-! Reconstruction independent of the height of the upper block. -/
namespace Stage98
open Stage95 Stage97
set_option maxHeartbeats 1500000

/-- Assigned portions c_i and remaining cofactors h_i of the three normalized
lower entries, normalized using a divisor F of the common difference. -/
def pieces98 (x y F : ℕ) (c h : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i≤2 → base98 F (x+i) (y+i) = c i * h i

def weight98 (y F : ℕ) :=
  F.gcd y * F.gcd (y+1) * F.gcd (y+2)

theorem weightBound98 {y F : ℕ} (hf : 0<F) : weight98 y F ≤ 2*F := by
  have he : weight98 y F = mass95 y (y+F) := by
    unfold weight98 mass95
    rw [show y+F+1=y+1+F by omega,show y+F+2=y+2+F by omega,
      Nat.gcd_self_add_right,Nat.gcd_self_add_right,Nat.gcd_self_add_right,
      Nat.gcd_comm y F,Nat.gcd_comm (y+1) F,Nat.gcd_comm (y+2) F]
  have hd := massGap95 (show y<y+F by omega)
  rw [←he,show y+F-y=F by omega] at hd
  exact Nat.le_of_dvd (by omega) hd

theorem pieceData98 {x y F u : ℕ} (hx : 0<x) (hxy : x<y) (hu : y-x=F*u)
    {c h : ℕ → ℕ} (hh : pieces98 x y F c h) :
    rows98 y F u c ∧ block95 x = weight98 y F * size98 c * size98 h := by
  have eq (i : ℕ) (hi : i≤2) : F.gcd (y+i)*(c i*h i) = x+i := by
    rw [←hh i hi]
    exact (syncBase98 (by omega : 0<x+i) (by omega : x+i<y+i) (by omega : y+i-(x+i)=F*u)).1
  constructor
  · intro i hi
    apply (syncRow98 (by omega : 0<x+i) (by omega : x+i<y+i)
      (by omega : y+i-(x+i)=F*u)).mp
    exact ⟨_,hh i hi⟩
  calc
    block95 x = (F.gcd (y+0)*(c 0*h 0)) * (F.gcd (y+1)*(c 1*h 1)) *
        (F.gcd (y+2)*(c 2*h 2)) := by rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)]; rfl
    _ = _ := by unfold weight98 size98; simp only [add_zero]; ring

/-- It suffices to keep the selected product FC as large as the
geometric mean of the three consecutive lower entries. -/
theorem pieceBound98 {x y F u : ℕ} (hx : 0<x) (hxy : x<y) (hu : y-x=F*u)
    {c h : ℕ → ℕ} (hh : pieces98 x y F c h)
    (hcap : weight98 y F * size98 h ≤ F^3 * size98 c^2) :
    x < F * size98 c := by
  have he := (pieceData98 hx hxy hu hh).2
  have hx3 : x^3 < block95 x := by unfold block95; nlinarith
  have hL : x^3 < (F*size98 c)^3 := by
    apply hx3.trans_le
    rw [he]
    convert Nat.mul_le_mul_right (size98 c) hcap using 1 <;> ring
  exact lt_of_not_ge (fun h => hL.not_ge (Nat.pow_le_pow_left h _))

/-- A simpler sufficient test independent of the height y. -/
theorem shortCap98 {y F : ℕ} (hf : 0<F) (c h : ℕ → ℕ)
    (hcap : 2*size98 h ≤ (F*size98 c)^2) :
    weight98 y F * size98 h ≤ F^3 * size98 c^2 := by
  calc
    _ ≤ 2*F * size98 h := Nat.mul_le_mul_right _ (weightBound98 hf)
    _ = F*(2*size98 h) := by ring
    _ ≤ F*(F*size98 c)^2 := Nat.mul_le_mul_left F hcap
    _ = _ := by ring

/-- A witness v of the three small congruences may be chosen
independently of x. The result is the unique lower entry for which
the chosen partial assignment satisfies the cofactor budget. -/
theorem reconstruct98 {x y F u v : ℕ} (hx : 0<x) (hxy : x<y) (hu : y-x=F*u)
    (hf : 2∣F) {c h : ℕ → ℕ} (hh : pieces98 x y F c h)
    (hcap : weight98 y F * size98 h ≤ F^3 * size98 c^2)
    (hv : rows98 y F v c) :
    x = (y - F*(v%size98 c)) % (F*size98 c) := by
  have hl := pieceBound98 hx hxy hu hh hcap
  have hmod := pack98 hx hxy hu hf (pieceData98 hx hxy hu hh).1 hv
  change u % size98 c = v % size98 c at hmod
  rw [←hmod]
  have he : y - F*(u%size98 c) = x + F*size98 c*(u/size98 c) := by
    have := congrArg (F*·) (Nat.mod_add_div u (size98 c))
    dsimp only at this
    rw [Nat.mul_add,←Nat.mul_assoc] at this
    omega
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

end Stage98
