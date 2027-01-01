import Cubic81

namespace Stage81
open Cubic850 Stage79
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Table for b*k/6 from the separate rational screening proof. -/
def top81 (u : ℕ) : ℕ :=
  if u≤3 then 35 else if u≤5 then 25 else if u≤7 then 20 else if u≤9 then 16
  else if u≤11 then 14 else if u≤13 then 12 else if u≤15 then 10 else if u≤17 then 9
  else if u≤19 then 8 else if u≤23 then 7 else if u≤27 then 6 else if u≤33 then 5
  else if u≤43 then 4 else if u≤57 then 3 else if u≤91 then 2 else 1

def holesList81 : List (ℕ × ℕ × ℕ) :=
  [(12,7,10),(12,11,7),(12,13,6),(12,43,2),(12,91,1),(18,13,4),
   (24,7,5),(24,13,3),(24,43,1),(30,7,4),(36,13,2),(42,11,2),
   (60,7,2),(72,13,1),(84,11,1),(120,7,1)]

def triples81 : List (ℕ × ℕ × ℕ) :=
  (List.range 91).flatMap fun j =>
    let u := 2*j+3
    (List.range (top81 u)).flatMap fun i =>
      let b := 6*(i+1)
      ((List.range (top81 u/(i+1))).map (fun n => (b,u,n+1))).filter fun z =>
        decide (Nat.Coprime z.2.2 u ∧ z ∉ holesList81)

def pairs81 := (triples81.filter (fun z => z.2.2 == 1)).map (fun z => (z.1,z.2.1))

theorem lengthsList81 : triples81.length = 652 ∧ pairs81.length = 306 := by decide +kernel

theorem limitsList81 :
    triples81.all (fun z => decide (z.1≤210 ∧ z.2.1≤183 ∧ z.2.2≤35 ∧
      z.1*z.2.1*z.2.2≤1098)) = true := by decide +kernel

theorem member81 {b u k : ℕ} (h6 : 6 ∣ b) (hb : 0<b) (hu : 3≤u) (ho : Odd u)
    (hk : 0<k) (hc : Nat.Coprime k u)
    (hu' : u≤183) (ht : b*k ≤ 6*top81 u) (hex : (b,u,k) ∉ holesList81) :
    (b,u,k) ∈ triples81 := by
  obtain ⟨i,hi⟩ := h6
  have hp : 0 < i := by omega
  have htop : i*k ≤ top81 u := by rw [hi,mul_assoc] at ht; omega
  have hil : i ≤ top81 u := (Nat.le_mul_of_pos_right i hk).trans htop
  obtain ⟨j,hj,hje⟩ : ∃ j : ℕ, j<91 ∧ u=2*j+3 := by
    have := Nat.odd_iff.mp ho
    exact ⟨u/2-1,by omega,by omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr hj,?_⟩
  simp only [←hje]
  apply List.mem_flatMap.mpr
  refine ⟨i-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hp,←hi]
  apply List.mem_filter.mpr
  have hdiv := (Nat.le_div_iff_mul_le hp).mpr (show k*i ≤ top81 u by rwa [mul_comm])
  exact ⟨List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel hk]⟩,
    decide_eq_true ⟨hc,hex⟩⟩

/-- The noncubic screening is not proved in this file. The argument
    called screen is explicit and the cubic case follows from sharp81 under scope80. -/
theorem screened81 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : Stage80.scope80 p)
    (screen : u≠3 → ∀ k : ℕ, 0<k → t-u=Nat.gcd (t-u) (p-1)*k → Nat.Coprime k u →
      u≤183 ∧ b*k≤6*top81 u ∧ (b,u,k) ∉ holesList81) :
    ∃ k : ℕ, t-u=Nat.gcd (t-u) (p-1)*k ∧ (b,u,k) ∈ triples81 := by
  have hh := h
  obtain ⟨_,_,_,_,_,_,h6,hb,_,_,hu,ho,_⟩ := hh
  by_cases h3 : u=3
  · subst u
    obtain ⟨k,hk,hg,hc,hbound,_⟩ := sharp81 h hpmin hca hm
    exact ⟨k,hg,member81 h6 hb hu ho hk hc (by decide) hbound (by simp [holesList81])⟩
  obtain ⟨k,hk,hg,hc,_⟩ := quotient79 h hpmin hca
  obtain ⟨hu',ht,hex⟩ := screen h3 k hk hg hc
  exact ⟨k,hg,member81 h6 hb hu ho hk hc hu' ht hex⟩

end Stage81

#print axioms Stage81.lengthsList81
#print axioms Stage81.limitsList81
#print axioms Stage81.member81
#print axioms Stage81.screened81
