import HeightBudget68
namespace Stage68
set_option maxHeartbeats 0

def chart68 (b u d : Nat) : Bool :=
  decide (3≤u ∧ u≤15 ∧ u%2=1 ∧ b*b+b*u≤d ∧ d<195+u*(b+1) ∧ d%2=1 ∧ d%3≠0)

def front68 (b : Nat) : List (Nat×Nat) :=
  ((List.range 16).flatMap (fun u => (List.range 390).map (fun d => (u,d)))).filter
    (fun z => chart68 b z.1 z.2)

def bennett68 (b : Nat) : List (Nat×Nat) :=
  (front68 b).filter (fun z => decide (z.1.Coprime z.2))

theorem chartMember68 (b u d : Nat)
    (hb : b=6∨b=12) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hl : b*b+b*u≤d) (hh : d<195+u*(b+1))
    (hod : Odd d) (h3d : ¬3∣d) : (u,d)∈front68 b := by
  have hb12 : b≤12 := by omega
  have H := Nat.mul_le_mul hu.2.1 (show b+1≤13 by omega)
  have hd : d<390 := by omega
  unfold front68
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨u,List.mem_range.mpr (by have := hu.2.1; omega),?_⟩
    exact List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩
  · unfold chart68
    exact decide_eq_true ⟨hu.1,hu.2.1,Nat.odd_iff.mp hu.2.2,hl,hh,Nat.odd_iff.mp hod,
      fun H => h3d (Nat.dvd_of_mod_eq_zero H)⟩

theorem bennettMember68 (b u d : Nat)
    (h : (u,d)∈front68 b) (hdu : d.Coprime u) :
    (u,d)∈bennett68 b := by
  unfold bennett68
  exact List.mem_filter.mpr ⟨h,decide_eq_true hdu.symm⟩

/-- Only the finite counts use native_decide; analytic coverage does not. -/
theorem counts68 :
    (front68 6).length=392 ∧ (front68 12).length=140 ∧
    (bennett68 6).length=355 ∧ (bennett68 12).length=127 := by native_decide

#print axioms Stage68.chartMember68
#print axioms Stage68.bennettMember68
#print axioms Stage68.counts68
end Stage68
