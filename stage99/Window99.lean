import Spread99

/-! Scale separation at the center and at both endpoints. -/
namespace Stage99
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

def window99 (x y i : ℕ) :=
  if i=1 then span99 x y else (x+1).gcd (y+1)

theorem windowRows99 {x y i : ℕ} (hx : 0<x) (hi : i≤2) :
    0<window99 x y i ∧ (x+i)^2 ≡ 1 [MOD window99 x y i] ∧
      (y+i)^2 ≡ 1 [MOD window99 x y i] := by
  let G := (x+1).gcd (y+1)
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have ha (z : ℕ) (hd : G∣z+1) : z^2 ≡ 1 [MOD G] := by
    apply Nat.ModEq.add_right_cancel' z
    rw [pow_two,show z*z+z=z*(z+1) by ring,add_comm 1]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)).trans
      (Nat.modEq_zero_iff_dvd.mpr hd).symm
  have hb (z M : ℕ) (hd : M∣z*(z+2)) : (z+1)^2 ≡ 1 [MOD M] := by
    rw [show (z+1)^2=z*(z+2)+1 by ring]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  have hc (z : ℕ) (hd : G∣z+1) : (z+2)^2 ≡ 1 [MOD G] := by
    have hh : z+2 ≡ 1 [MOD G] := by
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
    simpa only [one_pow] using hh.pow 2
  interval_cases i
  · exact ⟨hg,ha x (Nat.gcd_dvd_left _ _),ha y (Nat.gcd_dvd_right _ _)⟩
  · simp only [window99,if_true,span99]
    exact ⟨Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_pos_of_pos_left _ (by omega)),
      hb x _ (Nat.lcm_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)),
      hb y _ (Nat.lcm_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _))⟩
  exact ⟨hg,hc x (Nat.gcd_dvd_left _ _),hc y (Nat.gcd_dvd_right _ _)⟩

def rowWidth99 (x y i k : ℕ) :=
  width99 (y+i).primeFactors (fun p => bits99 p k) (x+i) (y+i)

theorem windowBound99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i k : ℕ} (hi : i≤2) (hk : 0<k) :
    (bits99 (window99 x y i) k)^2 < 24*rowWidth99 x y i k := by
  have hx' : 1<x := by
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
    have := Nat.le_of_dvd hx ((hs 0 (by decide) p hp).mpr h)
    have := hp.one_lt
    omega
  obtain ⟨hm,he,hf⟩ := windowRows99 hx hi
  unfold rowWidth99
  apply spread99 hm (by omega) (by omega) (fun _ _ h1 h2 => rankTwo98 hx hxy hs hi h1 h2)
    he hf _ (Finset.Subset.refl _) hk
  · intro p _
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (p^k)).le
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨h,(hs i hi p h).mp (Nat.dvd_of_mem_primeFactors hp),by omega⟩

theorem windowEscape99 {x y m i k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2) (hk : 0<k)
    (h : 24*rowWidth99 x y i k ≤ (bits99 (window99 x y i) k)^2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  exact (not_lt_of_ge h) (windowBound99 hx hxy (matchOfNoEscape96 hxy hd hn) hi hk)

end Stage99
