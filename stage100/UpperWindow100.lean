import UpperSpread100

/-! For every row, ordinary gcds give a family of upper bounds indexed
by two positive exponents. A failed bound forces an escaping prime. -/
namespace Stage100
open Stage95 Stage96 Stage98 Stage99
set_option maxHeartbeats 1500000

def step100 (i : ℕ) := if i=2 then 1 else 2

theorem windowStep100 {x y i : ℕ} (hxy : x<y) (hx : 0<x) (hi : i≤2) :
    (x+i)^step100 i ≡ 1 [MOD window99 x y i] ∧
    y+i ≡ x+i [MOD window99 x y i] := by
  constructor
  · by_cases h : i=2
    · subst i
      simp only [step100,window99,if_true,show (2:ℕ)≠1 by decide,if_false,pow_one]
      simpa only [zero_add] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left (x+1) (y+1))).add_right 1
    rw [step100,if_neg h]
    exact (windowRows99 (y:=y) hx hi).2.1
  apply Nat.ModEq.symm
  apply Nat.ModEq.add_right
  rw [Nat.modEq_iff_dvd' hxy.le,window99]
  split
  · apply Nat.lcm_dvd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    rw [show y-x=y+2-(x+2) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rw [show y-x=y+1-(x+1) by omega]
  exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

theorem windowBound100 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i k : ℕ} (hi : i≤2) (hk : 0<k) :
    (bits99 (window99 x y i) k)^2 ≤ 2*step100 i*rowWidth99 x y i k := by
  have hx' : 1<x := by
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
    have := Nat.le_of_dvd hx ((hs 0 (by decide) p hp).mpr h)
    have := hp.one_lt
    omega
  obtain ⟨he,hf⟩ := windowStep100 hxy hx hi
  unfold rowWidth99
  apply spreadStep100 (windowRows99 hx hi).1 (by omega) (by omega)
    (fun _ _ h1 h2 => rankTwo98 hx hxy hs hi h1 h2)
    (by unfold step100; split <;> decide) he hf _ (Finset.Subset.refl _) hk
  · intro p _
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (p^k)).le
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨h,(hs i hi p h).mp (Nat.dvd_of_mem_primeFactors hp),by omega⟩

/-- Each power pair gives an upper bound. Orient it by comparing the
actual integral masses at the chosen precision. -/
def cap100 (S : Finset ℕ) (w : ℕ → ℕ) (X Y : ℕ) :=
  let oriented := fun (U V : ℕ) =>
    mass99 S w U * mass99 S w (frac99 V U) -
      min (mass99 S w U) (mass99 S w V - mass99 S w U) *
      mass99 S w (U.gcd (frac99 V U))
  if mass99 S w X≤mass99 S w Y then oriented X Y else oriented Y X

theorem upperCap100 {S : Finset ℕ} {w : ℕ → ℕ} {X Y : ℕ}
    (hx : 0<X) (hy : 0<Y) :
    width99 S w X Y ≤ cap100 S w X Y := by
  unfold cap100
  dsimp only
  split
  · next h => have := upperOriented100 hx hy h; omega
  next h =>
    rw [widthSymm99]
    have := upperOriented100 hy hx (le_of_not_ge h)
    omega

def powerCap100 (x y i k s r : ℕ) :=
  cap100 (y+i).primeFactors (fun p => bits99 p k) ((x+i)^s) ((y+i)^r)

theorem powerBound100 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i k s r : ℕ} (hi : i≤2) (hk : 0<k) :
    s*r*(bits99 (window99 x y i) k)^2 ≤ 2*step100 i*powerCap100 x y i k s r := by
  have hh := Nat.mul_le_mul_left (s*r) (windowBound100 hx hxy hs hi hk)
  unfold rowWidth99 at hh
  rw [mul_left_comm (s*r) (2*step100 i),←widthPow100] at hh
  exact hh.trans (Nat.mul_le_mul_left _
    (upperCap100 (pow_pos (by omega : 0<x+i) s) (pow_pos (by omega : 0<y+i) r)))

theorem powerEscape100 {x y m i k s r : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2) (hk : 0<k)
    (h : 2*step100 i*powerCap100 x y i k s r < s*r*(bits99 (window99 x y i) k)^2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  exact (not_lt_of_ge (powerBound100 hx hxy (matchOfNoEscape96 hxy hd hn) hi hk)) h

end Stage100
