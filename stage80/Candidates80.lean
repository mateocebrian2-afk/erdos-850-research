import Binary80

namespace Stage80
open Cubic850 Stage78

/- The list describes the outer set after the separate paper argument.
   The product bound and the six exclusions are explicit hypotheses of
   candidateFamily80. The bound b ≤ 324 comes from binary80 under
   scope80 p. No claim is made that listed pairs yield solutions. -/

/-- Six pairs removed in the separate reduction. -/
def excluded80 : List (ℕ × ℕ) :=
  [(84,13),(72,15),(48,23),(30,37),(24,45),(18,61)]

/-- The arithmetic grid before the six exclusions. -/
def candidateGrid80 : List (ℕ × ℕ) :=
  (List.range 54).flatMap fun i =>
    let b := 6*(i+1)
    (List.range ((1110/b-1)/2)).map (fun j => (b,2*j+3))

def candidate80 : List (ℕ × ℕ) :=
  candidateGrid80.filter (fun z => decide (z ∉ excluded80))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem candidateLength80 : candidate80.length = 364 := by decide +kernel

theorem candidateNodup80 : candidate80.Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.Nodup.map _ List.nodup_range
    intro j k hjk
    simp only [Prod.mk.injEq] at hjk
    omega
  · apply List.nodup_range.imp
    intro i i' hne z hz hz'
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨j',_,he⟩ := List.mem_map.mp hz'
    simp only [Prod.mk.injEq] at he
    omega

theorem candidateGridMem80 (b u : ℕ) :
    (b,u) ∈ candidateGrid80 ↔
      6 ∣ b ∧ 0 < b ∧ b ≤ 324 ∧ Odd u ∧ 3 ≤ u ∧ b*u ≤ 1110 := by
  simp only [candidateGrid80,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,
    Nat.odd_iff]
  constructor
  · rintro ⟨i,hi,j,hj,hb,hu⟩
    rw [hb] at hj
    have hu' : u ≤ 1110 / b := by omega
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp hu'
  · rintro ⟨h6,hb,hb',ho,hu,hbu⟩
    have hu' : u ≤ 1110/b := (Nat.le_div_iff_mul_le hb).mpr (by rwa [mul_comm])
    have he : 6*(b/6-1+1) = b := by omega
    refine ⟨b/6-1,by omega,(u-3)/2,?_,he,by omega⟩
    rw [he]
    omega

theorem candidateMem80 (b u : ℕ) :
    (b,u) ∈ candidate80 ↔
      6 ∣ b ∧ 0 < b ∧ b ≤ 324 ∧ Odd u ∧ 3 ≤ u ∧ b*u ≤ 1110 ∧ (b,u) ∉ excluded80 := by
  rw [candidate80,List.mem_filter,candidateGridMem80,decide_eq_true_eq]
  tauto

theorem candidateU80 {b u : ℕ} (h : (b,u) ∈ candidate80) : u ≤ 185 := by
  obtain ⟨h6,hb,_,_,_,hbu,_⟩ := (candidateMem80 b u).mp h
  have H := Nat.mul_le_mul_right u (Nat.le_of_dvd hb h6)
  omega

/-- Only binary80 is used to infer the upper bound on b. The other
    two restrictions from the paper are supplied as hbu and hskip. -/
theorem candidateFamily80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000 < p) (hca : c < a) (hm : scope80 p)
    (hbu : b*u ≤ 1110) (hskip : (b,u) ∉ excluded80) :
    (b,u) ∈ candidate80 := by
  have hb' := binary80 h hpmin hca hm
  obtain ⟨_,_,_,_,_,_,h6,hb,_,_,hu,ho,_⟩ := h
  exact (candidateMem80 b u).mpr ⟨h6,hb,hb',ho,hu,hbu,hskip⟩

end Stage80

#print axioms Stage80.candidateLength80
#print axioms Stage80.candidateNodup80
#print axioms Stage80.candidateMem80
#print axioms Stage80.candidateU80
#print axioms Stage80.candidateFamily80
