import Close87

namespace Stage87
set_option maxHeartbeats 1000000

/-- An upper list of exponent pairs in the orientation d < b,
    indexed by u = 3(2i+3) and b = 6(j+1). -/
def pairs87 : List (ℕ × ℕ) :=
  (List.range 51).flatMap fun i =>
    (List.range (104 / (2*i+3))).map fun j => (6*(j+1),3*(2*i+3))

theorem count87 : pairs87.length = 181 ∧ pairs87.Nodup := by decide +kernel

theorem member87 {b u : ℕ} (hb : 6 ∣ b) (hb0 : 0 < b)
    (hu : 3 < u) (ho : Odd u) (h3 : 3 ∣ u) (hbu : b*u < 1890) :
    (b,u) ∈ pairs87 := by
  obtain ⟨m,hm⟩ := h3
  obtain ⟨j,hj⟩ := hb
  have he := Nat.odd_iff.mp ho
  have hk : j*m ≤ 104 := by
    rw [hj,hm,show 6*j*(3*m)=18*(j*m) by ring] at hbu
    omega
  have hm' : m ≤ 104 := (Nat.le_mul_of_pos_left m (by omega : 0<j)).trans hk
  let i := (m-3)/2
  have hi : 2*i+3=m := by unfold i; omega
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  refine ⟨j-1,List.mem_range.mpr ?_,?_⟩
  · rw [hi]
    have hl := (Nat.le_div_iff_mul_le (by omega : 0<m)).mpr hk
    omega
  · rw [hi,show j-1+1=j by omega,hj,hm]

/-- Every residual pair for odd multiples of three above three. -/
theorem residualPairs87 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 < u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hdb : d < b) : (b,u) ∈ pairs87 :=
  member87 hb hb0 hu ho h3
    (multiple87 hp hq h5 h11 ha hc hb hb0 hd hr ht hu.le ho h3 hx hy hdb)

end Stage87
#print axioms Stage87.count87
#print axioms Stage87.residualPairs87
