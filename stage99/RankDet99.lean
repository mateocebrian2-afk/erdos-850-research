import RankNormal99

/-! In the rank-five case the two adjacent determinants, after
division by their gcd t, are exact powers of the opposite odd bases. -/
namespace Stage99
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

theorem sideGcd99 {A a b u : ℕ} (hA : Odd A) :
    Nat.gcd (2*A^a) (2^(u+1)*A^b) = 2*A^(min a b) := by
  have hc := (Nat.coprime_two_right.mpr hA).symm.pow u a
  rw [pow_succ',mul_assoc 2 (2^u),Nat.gcd_mul_left,hc.gcd_mul_left_cancel_right]
  rcases le_total a b with h|h
  · rw [min_eq_left h,Nat.gcd_eq_left (pow_dvd_pow _ h)]
  rw [min_eq_right h,Nat.gcd_eq_right (pow_dvd_pow _ h)]

theorem detOfRows99 {x y m X Y A B a b c d u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ho : (x=X ∧ y=Y) ∨ (x=Y ∧ y=X))
    (hA : Odd A) (hB : Odd B) (ex : X=2*A^a) (ey : Y=2^(u+1)*A^b)
    (ex2 : X+2=2^(v+1)*B^c) (ey2 : Y+2=2*B^d) :
    let t := reducedStep96 x y m
    adjacent98 x y=t*B^(min c d) ∧ adjacent98 (x+1) (y+1)=t*A^(min a b) ∧
    y-x=2*t*Nat.gcd (X+1) (Y+1)*A^(min a b)*B^(min c d) := by
  have h0 : Nat.gcd x y=2*A^(min a b) := by
    have hh : Nat.gcd X Y=2*A^(min a b) := by rw [ex,ey,sideGcd99 hA]
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    exact (Nat.gcd_comm _ _).trans hh
  have h2 : Nat.gcd (x+2) (y+2)=2*B^(min c d) := by
    have hh : Nat.gcd (Y+2) (X+2)=2*B^(min c d) := by rw [ex2,ey2,sideGcd99 hB,min_comm d c]
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (Nat.gcd_comm _ _).trans hh
    exact hh
  have h1 : Nat.gcd (x+1) (y+1)=Nat.gcd (X+1) (Y+1) := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact Nat.gcd_comm _ _
  have hedge : edge96 x=2 := Nat.gcd_eq_right
    ((show 2∣Nat.gcd x y by rw [h0]; exact dvd_mul_right _ _).trans (Nat.gcd_dvd_left _ _))
  obtain ⟨h,h'⟩ := detEnds98 hx hxy hm
  rw [hedge,h2,mul_left_comm _ 2] at h
  rw [hedge,h0,mul_left_comm _ 2] at h'
  have hc := Nat.mul_left_cancel (by decide : 0<2) h
  have hc' := Nat.mul_left_cancel (by decide : 0<2) h'
  refine ⟨hc,hc',?_⟩
  rw [←gapDet98 x y,h0,h1,hc]
  ring

theorem rankDet99 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : relation99 x y) :
    let t := reducedStep96 x y m
    ∃ X Y A B a b c d u v : ℕ, ((x=X ∧ y=Y) ∨ (x=Y ∧ y=X)) ∧
    1<A ∧ 1<B ∧ Odd A ∧ Odd B ∧ Nat.Coprime A B ∧
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<u ∧ 0<v ∧ Nat.Coprime a b ∧ Nat.Coprime c d ∧
    X=2*A^a ∧ Y=2^(u+1)*A^b ∧ X+2=2^(v+1)*B^c ∧ Y+2=2*B^d ∧
    A^a+1=2^v*B^c ∧ B^d=2^u*A^b+1 ∧ same98 (X+1) (Y+1) ∧
    adjacent98 x y=t*B^(min c d) ∧ adjacent98 (x+1) (y+1)=t*A^(min a b) ∧
    y-x=2*t*Nat.gcd (X+1) (Y+1)*A^(min a b)*B^(min c d) := by
  obtain ⟨X,Y,ho,hn⟩ : ∃ X Y, ((x=X ∧ y=Y) ∨ (x=Y ∧ y=X)) ∧ normal99 X Y := by
    rcases rankNormal99 hx hxy hs hr with h|h
    · exact ⟨x,y,Or.inl ⟨rfl,rfl⟩,h⟩
    exact ⟨y,x,Or.inr ⟨rfl,rfl⟩,h⟩
  obtain ⟨A,B,a,b,c,d,u,v,hA,hB,oA,oB,hab,ha,hb,hc,hd,hu,hv,hab',hcd,ex,ey,ex2,ey2,hs'⟩ := hn
  obtain ⟨he,hf⟩ := normalEquations99 ex ey ex2 ey2
  exact ⟨X,Y,A,B,a,b,c,d,u,v,ho,hA,hB,oA,oB,hab,ha,hb,hc,hd,hu,hv,hab',hcd,ex,ey,ex2,ey2,
    he,hf,hs',detOfRows99 hx hxy hm ho oA oB ex ey ex2 ey2⟩

end Stage99
