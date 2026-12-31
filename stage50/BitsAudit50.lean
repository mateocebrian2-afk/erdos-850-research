import Std
namespace Stage50
/-- Residue tests used when E is not zero on the binary part of m.
    The analytic connection to X uses p^b=1 mod 8 (p odd, b even)
    and c≥a+3. This checks every possible k=E/2^(a−2) mod 8
    for the only relevant small exponents, a=5,7. -/
def mpow (l x n : Nat) : Nat :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega
def bitHit (a u k : Nat) : Bool :=
  let v := 2^(a-2)
  let m := 2^(a+3)
  (mpow m 3 (v*k) * mpow m (2^a+1) u)%m == 1
def bitCheck (a u k : Nat) : Bool :=
  !bitHit a u k || (5*k+u)%8==0
def cases : List (Nat × Nat × Nat) :=
  [5,7].flatMap fun a => [5,7].flatMap fun u => (List.range 8).map fun k => (a,u,k)
theorem allBits : cases.all (fun (a,u,k) => bitCheck a u k) = true := by native_decide

theorem period5 : mpow 256 3 64 = 1 := by native_decide
theorem period7 : mpow 1024 3 256 = 1 := by native_decide

/-- If a≥8 then the entire 2-part of every stage-50 period divides E. -/
theorem sixBits (a E : Nat) (ha : 8≤a) (h : 2^(a-2)∣E) : 64∣E := by
  have he : a-2=6+(a-8) := by omega
  rw [he,Nat.pow_add] at h
  exact Nat.dvd_trans (show 64∣2^6*2^(a-8) from Nat.dvd_mul_right _ _) h
end Stage50
#print axioms Stage50.allBits
#print axioms Stage50.period5
#print axioms Stage50.period7
#print axioms Stage50.sixBits
