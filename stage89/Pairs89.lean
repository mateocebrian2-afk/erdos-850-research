import Box89

namespace Stage89
open Cubic850
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def group89 (i : ℕ) : List (ℕ × ℕ) :=
  let u := 6*i+9
  let m := min 83 (max 1 ((budget89 u - 1)/(6*u)))
  (List.range m).map fun j => (6*(j+1),u)

def pairs89 : List (ℕ × ℕ) := (List.range 734).flatMap group89

theorem count89 : pairs89.length = 2213 := by decide +kernel

theorem distinct89 : pairs89.Nodup := by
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

theorem member89 {b u : ℕ} (h6 : 6 ∣ b) (hb : 0 < b) (hb' : b ≤ 498)
    (hu : 9 ≤ u) (hu' : u < 4410) (ho : Odd u) (h3 : 3 ∣ u)
    (hprod : 12 ≤ b → b*u < budget89 u) : (b,u) ∈ pairs89 := by
  let i := (u-9)/6
  have he : 6*i+9=u := by unfold i; have := Nat.odd_iff.mp ho; omega
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
  simp only [group89,he]
  refine List.mem_map.mpr ⟨b/6-1,List.mem_range.mpr ?_,by rw [show 6*(b/6-1+1)=b by omega]⟩
  rcases lt_or_ge b 12 with h|h
  · omega
  have hh : b/6 ≤ (budget89 u - 1)/(6*u) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<6*u)).mpr
    rw [←Nat.mul_assoc, Nat.div_mul_cancel h6]
    have := hprod h
    omega
  omega

/-- The target region for odd multiples of three strictly above three. -/
theorem projection89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b < d) (hu : 3 < u) (h3 : 3 ∣ u) :
    (b,u) ∈ pairs89 ∧ d < 283100000000000000000000 := by
  obtain ⟨_,_,_,_,_,_,h6,hb,_,_,_,ho,_⟩ := id H
  have hu9 : 9 ≤ u := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨hb',hu',_,hh,_,hd⟩ := box89 H hbd hu9
  exact ⟨member89 h6 hb hb' hu9 hu' ho h3 hh,hd⟩

end Stage89
#print axioms Stage89.count89
#print axioms Stage89.distinct89
#print axioms Stage89.projection89
