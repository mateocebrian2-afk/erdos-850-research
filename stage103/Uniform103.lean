import Slopes103

/-! One fixed pair of extremal primes works at every precision.
All comparisons of ratios are cross-multiplied over the naturals. -/
namespace Stage103
open Stage98 Stage99 Stage102
set_option maxHeartbeats 1500000

private theorem peak103 {S : Finset ℕ} {a b : ℕ → ℕ}
    (hs : S.Nonempty) (ha : ∀ p∈S, 0<a p) :
    ∃ p∈S, ∀ t∈S, b t*a p ≤ b p*a t := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert p S _ ih =>
    by_cases h : S.Nonempty
    · obtain ⟨q,hq,hm⟩ := ih h (fun t ht => ha t (Finset.mem_insert_of_mem ht))
      rcases le_total (b p*a q) (b q*a p) with hl|hl
      · refine ⟨q,Finset.mem_insert_of_mem hq,?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hl
        exact hm t ht
      refine ⟨p,Finset.mem_insert_self _ _,?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact le_rfl
      apply Nat.le_of_mul_le_mul_right _ (ha q (Finset.mem_insert_of_mem hq))
      calc
        _ = b t*a q*a p := by ring
        _ ≤ b q*a t*a p := Nat.mul_le_mul_right _ (hm t ht)
        _ = b q*a p*a t := by ring
        _ ≤ b p*a q*a t := Nat.mul_le_mul_right _ hl
        _ = _ := by ring
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨p,by simp,by simp⟩

private theorem transfer103 {a b : ℕ → ℕ} {N D u v p q : ℕ}
    (hu : 0<a u) (hv : 0<a v)
    (hp : b u*a p ≤ b p*a u) (hq : a v*b q ≤ a q*b v)
    (h : N*a u*a v + D*a u*b v ≤ D*b u*a v) :
    N*a p*a q + D*a p*b q ≤ D*b p*a q := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hu hv)
  calc
    _ = N*a u*a v*(a p*a q) + D*a u*a p*(a v*b q) := by ring
    _ ≤ N*a u*a v*(a p*a q) + D*a u*a p*(a q*b v) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
    _ = (N*a u*a v + D*a u*b v)*(a p*a q) := by ring
    _ ≤ D*b u*a v*(a p*a q) := Nat.mul_le_mul_right _ h
    _ = D*a v*a q*(b u*a p) := by ring
    _ ≤ D*a v*a q*(b p*a u) := Nat.mul_le_mul_left _ hp
    _ = _ := by ring

/-- The same two primes attain the largest and smallest multiplicity
ratios, and witness the quantitative lower bound for all k at this slot. -/
theorem uniformSlopes103 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) :
    let S := (y+i).primeFactors
    let a := (x+i).factorization
    let b := (y+i).factorization
    let C := if i=2 then 2 else 4
    ∃ p q : ℕ, p∈S ∧ q∈S ∧ p≠q ∧
      (∀ t∈S, b t*a p ≤ b p*a t ∧ a t*b q ≤ a q*b t) ∧
      ∀ k : ℕ, 0<k →
        let L := bits99 (window99 x y i) k
        let A := mass99 S (fun p => bits99 p k) (x+i)
        4*L^2*a p*a q + C*A^2*a p*b q ≤ C*A^2*b p*a q := by
  let S := (y+i).primeFactors
  let a := (x+i).factorization
  let b := (y+i).factorization
  let C := if i=2 then 2 else 4
  have ha (p : ℕ) (hp : p∈S) : 0<a p := by
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hp'.factorization_pos_of_dvd (by omega) ((hs i hi p hp').mpr hd)
  have hb (p : ℕ) (hp : p∈S) : 0<b p := by
    obtain ⟨hp',hd,hn⟩ := Nat.mem_primeFactors.mp hp
    exact hp'.factorization_pos_of_dvd hn hd
  have hS : S.Nonempty := by
    obtain ⟨p,_,hp,_⟩ := slopes103 hx hxy hs hi (by decide : 0<1)
    exact ⟨p,hp⟩
  obtain ⟨p,hp,hmax⟩ := peak103 (b:=b) hS ha
  obtain ⟨q,hq,hmin⟩ := peak103 (b:=a) hS hb
  have ht (k : ℕ) (hk : 0<k) :
      let L := bits99 (window99 x y i) k
      let A := mass99 S (fun r => bits99 r k) (x+i)
      4*L^2*a p*a q + C*A^2*a p*b q ≤ C*A^2*b p*a q := by
    obtain ⟨u,v,hu,hv,_,hs'⟩ := slopes103 hx hxy hs hi hk
    exact transfer103 (ha u hu) (ha v hv) (hmax u hu) (hmin v hv) hs'
  refine ⟨p,q,hp,hq,?_,fun t hm => ⟨hmax t hm,hmin t hm⟩,ht⟩
  rintro rfl
  have hh := ht 1 (by decide)
  dsimp only at hh
  rw [mul_right_comm _ (a p) (b p)] at hh
  have hL : 0<bits99 (window99 x y i) 1 := Nat.succ_pos _
  have := ha p hp
  have : 0<4*bits99 (window99 x y i) 1^2*a p*a p := by positivity
  omega

end Stage103
