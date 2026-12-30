import Once27
import Quince27
namespace Cubic850

theorem cinco_condicional (T : N13V.Techo11) {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d < b) :
    u ∈ [3,5,7,9,15] := by
  have hu := seis850 h hdb
  have hr := (general23 h).1
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,_,hu3,ho,htu,hx,hy⟩ := h
  rw [hr,pow_one] at hx
  have s : Baja23 p q a b c d t u := ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hdb,hu3,ho,htu,hx,hy⟩
  have h11' : u ≠ 11 := fun h => N13V.once_condicional T (h ▸ s)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu ⊢
  tauto

namespace P60
private theorem countFive {N : ℕ} {L : List ℕ}
    (hn : N=13824) (hl : L=[12171,11885,12227,10756,11838,11311,12472,4644,12037,11665]) :
    5*N=69120 ∧ (L.take 4).sum+L[6]! = 59511 ∧
      5*N-((L.take 4).sum+L[6]!)=9609 ∧ N-L[4]! = 1986 := by
  subst N L
  decide

theorem balance27 :
    let N := (divisors.map (fun B => (reps B).length)).sum
    let L := us.map countAt
    5*N=69120 ∧ (L.take 4).sum+L[6]! = 59511 ∧
      5*N-((L.take 4).sum+L[6]!)=9609 ∧ N-L[4]! = 1986 :=
  countFive profile rows_correct

end P60
end Cubic850
#print axioms Cubic850.cinco_condicional
#print axioms Cubic850.P60.balance27
