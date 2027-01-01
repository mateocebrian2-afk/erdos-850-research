import CubeGap103
import Window99

/-! A narrow interval of right multiplicity ratios forces a loss
of multiplicity in the center. All variables and exponents are unbounded. -/
namespace Stage103
open Stage95 Stage96 Stage98
set_option maxHeartbeats 1500000

def loss103 (a b : ℕ) := a / a.gcd b

theorem nextLoss103 {a b n r : ℕ} (ha : 0<a) (hab : a<b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → (a+1)^i ≠ (b+1)^j)
    (hr : 0<r) (hl : (a+1)^n ∣ (b+1)^r) :
    let t := loss103 a b
    ((b+1)^r ∣ (a+1)^(n+2) → a.gcd b+2*t≤t^2) ∧
    ((b+1)^r ∣ (a+1)^(n+3) → 1<t ∧ a<4*t^7) := by
  let M := a.gcd b
  let t := loss103 a b
  have hm : 0<M := Nat.gcd_pos_of_pos_left _ ha
  have he : t*M=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ht : 0<t := Nat.pos_of_mul_pos_right (b:=M) (by rw [he]; exact ha)
  have hy : b+1 ≡ 1 [MOD M] := by
    simpa only [zero_add] using (Nat.gcd_dvd_right a b).modEq_zero_nat.add_right 1
  constructor
  · intro hu
    exact squareGap103 hm ht (by omega) (by omega) (congrArg Nat.succ he.symm) hy hr hi hl hu
  intro hu
  obtain ⟨ht1,hh⟩ := cubeGap103 hm ht (by omega) (by omega) (congrArg Nat.succ he.symm) hy hr hi hl hu
  refine ⟨ht1,?_⟩
  calc
    a = t*M := he.symm
    _ < t*(4*t^6) := Nat.mul_lt_mul_of_pos_left hh ht
    _ = 4*t^7 := by ring

theorem rightLoss103 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : (x+2)^n ∣ (y+2)^r) :
    let t := loss103 (x+1) (y+1)
    ((y+2)^r ∣ (x+2)^(n+2) → (x+1).gcd (y+1)+2*t≤t^2) ∧
    ((y+2)^r ∣ (x+2)^(n+3) → 1<t ∧ x+1<4*t^7) := by
  exact nextLoss103 (by omega : 0<x+1) (by omega : x+1<y+1)
    (fun _ _ h h' => rankTwo98 hx hxy hs (by decide : 2≤2) h h') hr hl

theorem centerLoss103 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : (x+1)^n ∣ (y+1)^r) :
    let t := loss103 x y
    ((y+1)^r ∣ (x+1)^(n+2) → x.gcd y+2*t≤t^2) ∧
    ((y+1)^r ∣ (x+1)^(n+3) → 1<t ∧ x<4*t^7) := by
  exact nextLoss103 hx hxy
    (fun _ _ h h' => rankTwo98 hx hxy hs (by decide : 1≤2) h h') hr hl

theorem rightIntervalEscape103 {x y n r m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hr : 0<r)
    (hl : (x+2)^n ∣ (y+2)^r) (hu : (y+2)^r ∣ (x+2)^(n+3))
    (hsmall : loss103 (x+1) (y+1)=1 ∨ 4*loss103 (x+1) (y+1)^7≤x+1) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  obtain ⟨ht,hh⟩ := (rightLoss103 hx hxy (matchOfNoEscape96 hxy hd hn) hr hl).2 hu
  omega
end Stage103
