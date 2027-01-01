import Window99
import EqualMass102
import Box102
import BoxNat102

/-! Any support size. Compare ratios whose powers have the same parity
and pack the resulting diamond by an integer pigeonhole argument. -/
namespace Stage102
open Stage95 Stage96 Stage97 Stage98 Stage99
set_option maxHeartbeats 1500000

theorem spreadFour102 {M X Y k : ℕ} (hm : 0<M) (hx : 1<X) (hy : 1<Y)
    (hi : ∀ s r : ℕ, 0<s → 0<r → X^s≠Y^r)
    (he : X^2 ≡ 1 [MOD M]) (hf : X ≡ Y [MOD M])
    {S : Finset ℕ} (hs : X.primeFactors ⊆ S) (ht : Y.primeFactors ⊆ S)
    {w : ℕ → ℕ} (hk : 0<k) (hw : ∀ p∈S, p^k≤2^(w p)) :
    (bits99 M k)^2 ≤ 4*width99 S w X Y := by
  obtain ⟨h1,h2,h3,h4⟩ := equalMass102 hm hx hy hi he hf hs ht hk hw
  have hl : 0<bits99 M k := Nat.succ_pos _
  have ha : 0<mass99 S w X := by omega
  by_contra! h
  obtain ⟨r,s,hn,hp,hh⟩ := box102 (B:=mass99 S w Y) ha h3 h
  exact (not_lt_of_ge (boxNat102 ha h1 h2 (fun r s e hr h => h4 r s e hr (Or.inl h)) r s hn hp)) hh

theorem windowCongr102 {x y : ℕ} (hxy : x<y) (i : ℕ) :
    x+i ≡ y+i [MOD window99 x y i] := by
  apply Nat.ModEq.add_right
  rw [Nat.modEq_iff_dvd' hxy.le]
  have aux (n : ℕ) : (x+n).gcd (y+n) ∣ y-x := by
    rw [show y-x=y+n-(x+n) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  unfold window99
  split
  · exact Nat.lcm_dvd (aux 0) (aux 2)
  exact aux 1

theorem windowBound102 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i k : ℕ} (hi : i≤2) (hk : 0<k) :
    (bits99 (window99 x y i) k)^2 ≤ 4*rowWidth99 x y i k := by
  have hx' : 1<x := by
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
    have := Nat.le_of_dvd hx ((hs 0 (by decide) p hp).mpr h)
    have := hp.one_lt
    omega
  obtain ⟨hm,he,_⟩ := windowRows99 hx hi
  unfold rowWidth99
  apply spreadFour102 hm (by omega) (by omega) (fun _ _ h1 h2 => rankTwo98 hx hxy hs hi h1 h2)
    he (windowCongr102 hxy i) _ (Finset.Subset.refl _) hk
  · intro p _
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (p^k)).le
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨h,(hs i hi p h).mp (Nat.dvd_of_mem_primeFactors hp),by omega⟩

theorem windowEscape102 {x y m i k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2) (hk : 0<k)
    (h : 4*rowWidth99 x y i k < (bits99 (window99 x y i) k)^2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  exact (not_le_of_gt h) (windowBound102 hx hxy (matchOfNoEscape96 hxy hd hn) hi hk)

end Stage102
