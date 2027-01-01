import Box90

namespace Stage90
open Cubic850
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def group90 (i : ℕ) : List (ℕ × ℕ) :=
  let u := 6*i+9
  let m := min 83 (max (if u ≤ 75 then 22 else 0) (6507/(6*u)))
  (List.range m).map fun j => (6*(j+1),u)

def pairs90 : List (ℕ × ℕ) := (List.range 180).flatMap group90

theorem count90 : pairs90.length = 844 := by decide +kernel

theorem distinct90 : pairs90.Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro i _
    apply List.Nodup.map _ List.nodup_range
    intro x y he
    have hh : 6*(x+1) = 6*(y+1) := congrArg Prod.fst he
    omega
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j hij z zi zj
    obtain ⟨a,_,ha⟩ := List.mem_map.mp zi
    obtain ⟨b,_,hb⟩ := List.mem_map.mp zj
    have hh : 6*i+9=6*j+9 := congrArg Prod.snd (ha.trans hb.symm)
    omega

theorem member90 {b u : ℕ} (h6 : 6 ∣ b) (hb : 0 < b) (hb' : b ≤ 498)
    (hu : 9 ≤ u) (hu' : u ≤ 1084) (ho : Odd u) (h3 : 3 ∣ u)
    (hprod : b*u < 6508 ∨ (b ≤ 132 ∧ u ≤ 75)) : (b,u) ∈ pairs90 := by
  let i := (u-9)/6
  have he : 6*i+9=u := by unfold i; have := Nat.odd_iff.mp ho; omega
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
  simp only [group90,he]
  refine List.mem_map.mpr ⟨b/6-1,List.mem_range.mpr ?_,by rw [show 6*(b/6-1+1)=b by omega]⟩
  rcases hprod with h|⟨h,h'⟩
  · have hh : b/6 ≤ 6507/(6*u) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<6*u)).mpr
      rw [←Nat.mul_assoc, Nat.div_mul_cancel h6]
      omega
    omega
  · rw [if_pos h']
    omega

/-- Exact specification of the finite list, independent of the family. -/
theorem mem_pairs90 {b u : ℕ} : (b,u) ∈ pairs90 ↔
    6 ∣ b ∧ 0 < b ∧ b ≤ 498 ∧ 9 ≤ u ∧ u ≤ 1084 ∧ Odd u ∧ 3 ∣ u ∧
      (b*u < 6508 ∨ (b ≤ 132 ∧ u ≤ 75)) := by
  constructor
  · intro h
    obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,hij⟩ := List.mem_map.mp hh
    have hu : 6*i+9=u := congrArg Prod.snd hij
    have hb : 6*(j+1)=b := congrArg Prod.fst hij
    rw [List.mem_range] at hi hj
    change j < min 83 (max (if 6*i+9 ≤ 75 then 22 else 0) (6507/(6*(6*i+9)))) at hj
    rw [hu] at hj
    refine ⟨by omega,by omega,by omega,by omega,by omega,Nat.odd_iff.mpr (by omega),by omega,?_⟩
    by_cases h0 : j+1 ≤ 6507/(6*u)
    · have h1 := (Nat.le_div_iff_mul_le (by omega : 0<6*u)).mp h0
      rw [←Nat.mul_assoc,Nat.mul_comm (j+1) 6,hb] at h1
      exact Or.inl (by omega)
    · split_ifs at hj <;> omega
  · rintro ⟨h6,hb,hb',hu,hu',ho,h3,hprod⟩
    exact member90 h6 hb hb' hu hu' ho h3 hprod

/-- The target region for odd multiples of three strictly above three. -/
theorem projection90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b < d) (hu : 3 < u) (h3 : 3 ∣ u) :
    (b,u) ∈ pairs90 ∧ d < 104200000000000000000000 := by
  obtain ⟨_,_,_,_,_,_,h6,hb,_,_,_,ho,_⟩ := id H
  have hu9 : 9 ≤ u := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨hb',hu',hh,_,hd⟩ := box90 H hbd hu9
  exact ⟨member90 h6 hb hb' hu9 hu' ho h3 hh,hd⟩

end Stage90
#print axioms Stage90.count90
#print axioms Stage90.distinct90
#print axioms Stage90.mem_pairs90
#print axioms Stage90.projection90
