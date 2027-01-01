import Size98
import GapHalf98
import Force97

/-! Synchronize after all forced lifts, imposing rank on each individual row. -/
namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

def independent98 (a b : ℕ) : Prop :=
  ∀ r s : ℕ, 0<r → 0<s → a^r≠b^s

def ranked98 (y F i u : ℕ) : Prop :=
  let b := y+i
  let a := b-F*u
  u∈fibre98 F b ∧ independent98 a b ∧
  ((i=0 ∨ i=2) → 2∣b → independent98 (a/2) (b/2))

def rankJoint98 (y F k : ℕ) : Prop :=
  ∃ c : ℕ, ∀ i : ℕ, i≤2 → ∃ u, ranked98 y F i u ∧ u ≡ c [MOD k]

theorem rankNecessary98 {y F x : ℕ} (h : match98 x y)
    (cert : Forced97 y (upperRad95 y) 2 F) (k : ℕ) : rankJoint98 y F k := by
  obtain ⟨hx,hxy,hs⟩ := h
  have hr := (upperInclusion95 hxy).mp (fun i hi p hp => (hs i hi p hp).mpr)
  have hd := forcedDvd97 hx hxy hr (fun i hi p hp => (hs i hi p hp).mp) cert
  have hf := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,?_⟩
  intro i hi
  refine ⟨u,?_,Nat.ModEq.refl _⟩
  unfold ranked98
  dsimp only
  rw [show y+i-F*u=x+i by omega]
  exact ⟨toCommon98 ⟨hx,hxy,hs⟩ hf hu i hi,
    fun _ _ hr hs' => rankTwo98 hx hxy hs hi hr hs',
    fun he hb _ _ hr hs' =>
      rankHalf98 hx hxy hs he ((hs i hi 2 Nat.prime_two).mpr hb) hr hs'⟩

theorem liftEscape98 {y F k : ℕ} (cert : Forced97 y (upperRad95 y) 2 F)
    (reject : ¬rankJoint98 y F k)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hr : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  exact reject (rankNecessary98 ⟨hx,hxy,matchOfNoEscape96 hxy hr hn⟩ cert k)

theorem liftExact98 {y n F : ℕ} (hy : 0<y) (hn : 0<n)
    (cert : Forced97 y (upperRad95 y) 2 F) (hf : 0<F) (hr : upperRad95 y∣F) :
    ∃ k, primePower98 k ∧ k^n≤constant98 n*(y+2) ∧
      ((∃ x, match98 x y) ↔ rankJoint98 y F k) := by
  obtain ⟨k,hk,hb,hs⟩ := subpower98 hy hf hn
  refine ⟨k,hk,hb,fun ⟨_,h⟩ => rankNecessary98 h cert k,?_⟩
  rintro ⟨c,hc⟩
  have ht : joint98 y F k := by
    refine ⟨c,?_⟩
    intro i hi
    obtain ⟨u,hu,he⟩ := hc i hi
    exact ⟨u,hu.1,he⟩
  obtain ⟨u,hu⟩ := (syncIff98 hs).mpr ht
  exact ⟨_,(fromCommon98 hy hf hr hu).1⟩

theorem singleOddEscape98 {y F i : ℕ} (cert : Forced97 y (upperRad95 y) 2 F)
    (h4 : 4∣F) (hi : i=0 ∨ i=2) (hb : (y+i)%4=2)
    (ho : ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p≠2 ∧ q≠2 ∧ p∣y+i ∧ q∣y+i)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hr : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  have hs := matchOfNoEscape96 hxy hr hn
  have := h4.trans (forcedDvd97 hx hxy hr (fun i hi p hp => (hs i hi p hp).mp) cert)
  obtain ⟨p,q,hp,hq,hne,hp2,hq2,hd,hd'⟩ := twoOdd98 hx hxy hs hi (by omega) hb
  exact ho ⟨p,q,hp,hq,hne,hp2,hq2,(hs i (by omega) p hp).mp hd,(hs i (by omega) q hq).mp hd'⟩

end Stage98
