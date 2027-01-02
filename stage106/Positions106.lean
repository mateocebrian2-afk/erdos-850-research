import Quartic106
import NormParity106
import Pure106
import ParityOne105
import Growth103

/-! Locating a cubic rise and an actual decrease, or three separate
large rises if the lower block divides the upper block entry by entry. -/
namespace Stage106
open Stage95 Stage96 Stage98 Stage103 Stage105
set_option maxHeartbeats 1500000

def rise106 (x y i p k : ℕ) : Prop :=
  p.Prime ∧ p∣x+i ∧ k*(x+i).factorization p < (y+i).factorization p

def drop106 (x y i p : ℕ) : Prop :=
  p.Prime ∧ p∣x+i ∧ (y+i).factorization p < (x+i).factorization p

def mixed106 (x y : ℕ) : Prop :=
  ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ rise106 x y i p 3 ∧ drop106 x y j q

def monotone106 (x y : ℕ) : Prop := ∀ i : ℕ, i≤2 → x+i∣y+i

theorem up106 {x y i k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ j : ℕ, j≤2 → same98 (x+j) (y+j)) (hi : i≤2)
    (h : ¬ y+i∣(x+i)^k) : ∃ p, rise106 x y i p k := by
  obtain ⟨p,hp,hd,hv⟩ := witness103 (by omega : 0<y+i) (by omega : 0<x+i)
    (show ¬(y+i)^1∣(x+i)^k by simpa)
  rw [one_mul] at hv
  exact ⟨p,hp,(hs i hi p hp).mpr hd,hv⟩

theorem down106 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (h : ¬ x+i∣y+i) : ∃ p, drop106 x y i p := by
  obtain ⟨p,hp,hd,hv⟩ := witness103 (by omega : 0<x+i) (by omega : 0<y+i)
    (show ¬(x+i)^1∣(y+i)^1 by simpa)
  rw [one_mul,one_mul] at hv
  exact ⟨p,hp,hd,hv⟩

theorem shared106 {x i j p : ℕ} (hi : i≤2) (hj : j≤2) (hn : i≠j)
    (hp : p.Prime) (ha : p∣x+i) (hb : p∣x+j) :
    p=2 ∧ (i=0 ∧ j=2 ∨ i=2 ∧ j=0) := by
  have hh := hp.two_le
  rcases lt_or_gt_of_ne hn with h|h
  · have := Nat.le_of_dvd (show 0<x+j-(x+i) by omega) (Nat.dvd_sub hb ha)
    omega
  have := Nat.le_of_dvd (show 0<x+i-(x+j) by omega) (Nat.dvd_sub ha hb)
  omega

theorem sides106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ j : ℕ, j≤2 → same98 (x+j) (y+j)) (hc : x+1∣y+1) :
    (¬y∣x^3) ∧ (¬y+2∣(x+2)^3) := by
  refine ⟨leftFree106 hx hxy hs hc,?_⟩
  intro hu
  exact rightFree103 (n:=0) hx hxy hs (by decide : 0<1) hc (by simp) (by simpa)

theorem purePositions106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : monotone106 x y) :
    (∃ p, rise106 x y 0 p 4) ∧ (∃ p, rise106 x y 1 p 6) ∧
    (∃ p, rise106 x y 2 p 4) ∧ (∃ i p, (i=0 ∨ i=2) ∧ rise106 x y i p 6) := by
  have h0 := hd 0 (by decide)
  have hc := hd 1 (by decide)
  have h2 := hd 2 (by decide)
  have h := pure106 hx hxy hs hd
  refine ⟨up106 hx hxy hs (by decide) (leftFour106 hx hxy hs hc h0),
    up106 hx hxy hs (by decide) h.1,up106 hx hxy hs (by decide) ?_,?_⟩
  · intro hu
    exact rightFree103 (n:=1) hx hxy hs (by decide : 0<1) hc (by simpa) (by simpa)
  rcases h.2 with hh|hh
  · obtain ⟨p,hp⟩ := up106 (i:=0) hx hxy hs (by decide) hh
    exact ⟨0,p,Or.inl rfl,hp⟩
  obtain ⟨p,hp⟩ := up106 (i:=2) hx hxy hs (by decide) hh
  exact ⟨2,p,Or.inr rfl,hp⟩

end Stage106
