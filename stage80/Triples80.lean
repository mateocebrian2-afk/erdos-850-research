import Candidates80
import Outer80

namespace Stage80
open Stage78 Cubic850
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def factors80 (b u : ℕ) : List ℕ :=
  ((List.range ((cutoff80 u-1)/(2*b))).map (·+1)).filter (fun k => decide (Nat.Coprime k u))

def triples80 : List ((ℕ × ℕ) × ℕ) :=
  candidate80.flatMap fun p => (factors80 p.1 p.2).map fun k => (p,k)

theorem tripleFamily80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p)
    (hbu : b*u ≤ 1110) (hskip : (b,u) ∉ excluded80) :
    ∃ k : ℕ, t-u=Nat.gcd (t-u) (p-1)*k ∧ ((b,u),k) ∈ triples80 := by
  have H := candidateFamily80 h hpmin hca hm hbu hskip
  obtain ⟨k,hk,hg,hc,hle⟩ := multiplier80 h hpmin hca hm (candidateU80 H)
  have hb := ((candidateMem80 b u).mp H).2.1
  have hdiv : k≤(cutoff80 u-1)/(2*b) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*b)).mpr
    rw [mul_comm]
    omega
  refine ⟨k,hg,List.mem_flatMap.mpr ⟨(b,u),H,List.mem_map.mpr ⟨k,?_,rfl⟩⟩⟩
  change k ∈ factors80 b u
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by omega⟩,decide_eq_true hc⟩

theorem sixThree80 : (factors80 6 3).length = 48 := by decide +kernel

theorem tripleLength80 : triples80.length = 10213 := by
  rw [triples80,List.length_flatMap]
  simp only [List.length_map]
  decide +kernel

end Stage80

#print axioms Stage80.tripleFamily80
#print axioms Stage80.sixThree80
#print axioms Stage80.tripleLength80
