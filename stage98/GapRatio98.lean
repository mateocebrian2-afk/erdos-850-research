import GapCommon98

/-! A match reconstructed from two adjacent reduced ratios. -/
namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1800000

def same98 (x y : ℕ) := ∀ p : ℕ, p.Prime → (p∣x ↔ p∣y)
def contained98 (a b : ℕ) := ∀ p : ℕ, p.Prime → p∣a → p∣b

/-- All tests are in the four products of signed changes. -/
def ratioTest98 (n d u v : ℕ) : Prop :=
  let C := det98 n d u v
  let M := n-d
  let H := u-v
  0<C ∧ C∣M ∧ C∣H ∧
  contained98 (n*d) H ∧ contained98 (u*v) M ∧
  contained98 ((d*H+2*C)*(n*H+2*C)) (2*C)

/-- x and y are determined by the two ratios, with no free common factor. -/
def realized98 (x y n d u v : ℕ) : Prop :=
  0<x ∧ x<y ∧ same98 x y ∧ same98 (x+1) (y+1) ∧ same98 (x+2) (y+2) ∧
  part95 y x 1=n ∧ part95 x y 1=d ∧ part95 (y+1) (x+1) 1=u ∧ part95 (x+1) (y+1) 1=v

private theorem slot {x y : ℕ} (hs : same98 x y) :
    contained98 (part95 y x 1 * part95 x y 1) (Nat.gcd x y) := by
  intro p hp h
  have he := hs p hp
  rcases hp.dvd_mul.mp h with ha|hb
  · have hh : p∣y := ha.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    exact Nat.dvd_gcd (he.mpr hh) hh
  have hh : p∣x := hb.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  exact Nat.dvd_gcd hh (he.mp hh)

theorem oppositeSupport98 {x y : ℕ} (hxy : x<y)
    (h2 : same98 (x+2) (y+2)) :
    contained98 ((x+2)*(y+2)) (2*adjacent98 x y) := by
  intro p hp hd
  by_cases h : p=2
  · rw [h]; exact dvd_mul_right _ _
  have hs := h2 p hp
  have hu : p∣x+2 := (hp.dvd_mul.mp hd).elim id hs.mpr
  have hg : p∣y-x := by
    rw [show y-x=y+2-(x+2) by omega]
    exact Nat.dvd_sub (hs.mp hu) hu
  rw [←gapDet98 x y] at hg
  rcases hp.dvd_mul.mp hg with hc|hl
  · exact dvd_mul_of_dvd_right hc _
  rcases hp.dvd_mul.mp hl with ha|hb
  · have hh := (Nat.dvd_add_right (ha.trans (Nat.gcd_dvd_left _ _))).mp hu
    exact (h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)).elim
  exact (hp.not_dvd_one ((Nat.dvd_add_right (hb.trans (Nat.gcd_dvd_left _ _))).mp hu)).elim

theorem reconstructRatio98 {x y n d u v : ℕ} (h : realized98 x y n d u v) :
    let C := det98 n d u v
    x=(u-v)/C*d ∧ y=(u-v)/C*n ∧ y-x=Nat.lcm (n-d) (u-v) := by
  obtain ⟨hx,hxy,_,_,_,rfl,rfl,rfl,rfl⟩ := h
  change x=localStep97 x y 1 / adjacent98 x y * _ ∧
    y=localStep97 x y 1 / adjacent98 x y * _ ∧ y-x=Nat.lcm (localStep97 x y 0) (localStep97 x y 1)
  have he : localStep97 x y 1 / adjacent98 x y=Nat.gcd x y := by
    rw [(stepDet98 hx).2,Nat.mul_div_cancel_left _ (detPositive98 hxy)]
  rw [he,(reduce98 x y).1,(reduce98 x y).2,detLcm98 hx hxy]
  exact ⟨rfl,rfl,rfl⟩

theorem necessary98 {x y n d u v : ℕ} (h : realized98 x y n d u v) :
    ratioTest98 n d u v := by
  obtain ⟨hx,hxy,h0,h1,h2,rfl,rfl,rfl,rfl⟩ := h
  let C := adjacent98 x y
  let d := part95 x y 1
  let n := part95 y x 1
  let v := part95 (x+1) (y+1) 1
  let u := part95 (y+1) (x+1) 1
  have he : n-d=C*Nat.gcd (x+1) (y+1) := (stepDet98 hx).1
  have hu : u-v=C*Nat.gcd x y := (stepDet98 hx).2
  refine ⟨detPositive98 hxy,⟨_,he⟩,⟨_,hu⟩,?_,?_,?_⟩
  · intro p hp hd
    change p∣u-v
    rw [hu]
    exact dvd_mul_of_dvd_right (slot h0 p hp hd) _
  · intro p hp hd
    change p∣n-d
    rw [he]
    exact dvd_mul_of_dvd_right (slot h1 p hp hd) _
  intro p hp hd
  change p∣(d*(u-v)+2*C)*(n*(u-v)+2*C) at hd
  have hm : d*(u-v)+2*C=C*(x+2) := by
    rw [hu]; conv_rhs => rw [←(show Nat.gcd x y*d=x from (reduce98 x y).1)]
    ring
  have hn : n*(u-v)+2*C=C*(y+2) := by
    rw [hu]; conv_rhs => rw [←(show Nat.gcd x y*n=y from (reduce98 x y).2)]
    ring
  rw [hm,hn,mul_mul_mul_comm] at hd
  rcases hp.dvd_mul.mp hd with hc|ha
  · exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp hc).elim id id) _
  exact oppositeSupport98 hxy h2 p hp ha

end Stage98
