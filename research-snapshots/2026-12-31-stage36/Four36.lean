import Final35
import Cierre11_28
namespace Cubic850
/-- Only four exponents remain in the descending orientation. -/
theorem cuatro850 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d < b) :
    u ∈ [3,5,7,9] := by
  have hu := cinco850 h hdb
  have hr := (general23 h).1
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,_,hu3,ho,htu,hx,hy⟩ := h
  rw [hr,pow_one] at hx
  have s : Baja23 p q a b c d t u := ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hdb,hu3,ho,htu,hx,hy⟩
  have h15 : u ≠ 15 := fun h => N35.exclusion15 (h ▸ s)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu ⊢
  tauto
end Cubic850
#print axioms Cubic850.cuatro850
