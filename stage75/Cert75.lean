import Data75
namespace Stage75
set_option maxHeartbeats 1500000

def check75 (k u : ℕ) : Bool :=
  let A := num75 k u
  let B := den75 k u
  cert75 A B u (3*k+1) && denomOK75 (val75 k) B &&
    decide (2*val75 k≤4*(3*k) ∧ A.length≤2*k+1 ∧ B.length≤k+1 ∧
      (A.map (fun x => |x|)).sum≤(970000000000000:ℤ)^2 ∧
      (B.map (fun x => |x|)).sum≤(970000000000000:ℤ)^2)

def test75 : Bool :=
  (List.range 13).all fun i => (List.range 7).all fun j => check75 (i+1) (2*j+3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem table75 : test75=true := by decide +kernel

theorem all75 (k u : ℕ) (hk : 1≤k) (hk13 : k≤13)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) : check75 k u=true := by
  obtain ⟨m,hm⟩ := hu.2.2
  have H := List.all_eq_true.mp table75 (k-1) (List.mem_range.mpr (by omega))
  have H' := List.all_eq_true.mp H (m-1) (List.mem_range.mpr (by omega))
  rw [show k-1+1=k by omega,show 2*(m-1)+3=u by omega] at H'
  exact H'

end Stage75
#print axioms Stage75.all75
