import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Stage86
open Finset
set_option maxHeartbeats 1300000

private abbrev Pt86 (I V : ℕ) := Fin I × Fin I × Fin V

private def diff86 (x y : ℕ) : ℤ := (x : ℤ) - y

private theorem close86 {x y d : ℕ} (hd : 0 < d) (he : x/d=y/d) :
    (diff86 x y).natAbs < d := by
  have hx := Nat.div_add_mod x d
  rw [he] at hx
  have hy := Nat.div_add_mod y d
  have h1 := Nat.mod_lt x hd
  have h2 := Nat.mod_lt y hd
  unfold diff86
  omega

private theorem boxCount86 {I V B h C : ℕ} (hp : 0<B) (hb : B≤I)
    (hc : I*V ≤ C*(300*h)) (hv : V=100000*h^2) (hh : 46≤h) :
    (I/B+1)*(V*B/(1000*h)+1) < C := by
  have hvb : 4000*h ≤ V*B := by
    have hv0 : 4000*h ≤ V := by rw [hv]; nlinarith
    exact hv0.trans (Nat.le_mul_of_pos_right _ hp)
  have h1 : (I/B+1)*B ≤ 2*I := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self I B
    omega
  have h2 : (V*B/(1000*h)+1)*(4000*h) ≤ 5*(V*B) := by
    have hm := Nat.div_mul_le_self (V*B) (1000*h)
    rw [show 4000*h = 4*(1000*h) by ring,mul_left_comm,add_mul,one_mul]
    omega
  have hh1 : 0<I := hp.trans_le hb
  have hh2 : 0<V := by rw [hv]; positivity
  apply (Nat.mul_lt_mul_right (show 0<B*(4000*h) by positivity)).mp
  calc
    _ = (I/B+1)*B*((V*B/(1000*h)+1)*(4000*h)) := by ring
    _ ≤ 2*I*(5*(V*B)) := Nat.mul_le_mul h1 h2
    _ = 10*(I*V)*B := by ring
    _ < 12*(I*V)*B := by gcongr; norm_num
    _ ≤ 12*(C*(300*h))*B := by gcongr
    _ ≤ C*(B*(4000*h)) := by
      rw [show 12*(C*(300*h))*B = C*(B*(3600*h)) by ring]
      gcongr
      norm_num

variable {I V M E T h p : ℕ}

private def D86 (x y : Pt86 I V) : ℕ :=
  max (diff86 x.1.val y.1.val).natAbs (diff86 x.2.1.val y.2.1.val).natAbs

private theorem narrow86 (x y : Pt86 I V) : D86 x y < I := by
  unfold D86 diff86
  omega

private theorem shortest86 (S : Finset (Pt86 I V)) (hc : I*V ≤ S.card*(300*h))
    (hI : 600*h < I) (hV : V=100000*h^2) (hh : 46≤h) :
    ∃ x ∈ S, ∃ y ∈ S, x.2.2=y.2.2 ∧ 0 < D86 x y ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.2.2=v.2.2 → D86 x y ≤ D86 u v := by
  have hv : 0<V := by rw [hV]; positivity
  have hlt : #(univ : Finset (Fin V)) < S.card := by
    rw [card_univ, Fintype.card_fin]
    by_contra! hle
    have := (Nat.mul_le_mul_right (300*h) hle)
    have hgt := Nat.mul_lt_mul_of_pos_right (show 300*h<I by omega) hv
    rw [mul_comm (300*h) V] at hgt
    omega
  obtain ⟨x,hx,y,hy,hxy,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f:=fun a : Pt86 I V => a.2.2) (by intro a _; exact mem_univ _)
  let pairs := (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ z.1.2.2=z.2.2.2
  have hpt : (x,y) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy,he⟩
  obtain ⟨⟨u,v⟩,huv,hmin⟩ := exists_min_image pairs (fun z => D86 z.1 z.2) ⟨_,hpt⟩
  obtain ⟨huv',hne,heq⟩ := mem_filter.mp huv
  obtain ⟨hu,hv'⟩ := mem_product.mp huv'
  refine ⟨u,hu,v,hv',heq,?_,?_⟩
  · by_contra! h
    apply hne
    unfold D86 diff86 at h
    exact Prod.ext (Fin.ext (by dsimp;omega)) (Prod.ext (Fin.ext (by dsimp;omega)) heq)
  · intro a ha b hb hn he'
    exact hmin (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hn,he'⟩)


private theorem detField86 {F : Type} [Field F] {a b x y r s : F}
    (hab : a≠0 ∨ b≠0) (h1 : a*x+b*y=0) (h2 : a*r+b*s=0) :
    x*s-y*r=0 := by
  rcases hab with ha|hb
  · apply mul_left_cancel₀ ha
    linear_combination s*h1-y*h2
  · apply mul_left_cancel₀ hb
    linear_combination x*h2-r*h1

private theorem detSmall86 {u v r s z : ℤ}
    (huv : max u.natAbs v.natAbs ≤ I) (hrs : max r.natAbs s.natAbs ≤ I)
    (hz : z.natAbs * max u.natAbs v.natAbs ≤ 1000*h)
    (hbig : 2*M*I^2+1000*h*(E+T)<p) :
    ((M:ℤ)*(u*s-v*r)+(z*u*T-z*v*E)).natAbs < p := by
  apply lt_of_le_of_lt (Int.natAbs_add_le _ _) (lt_of_le_of_lt _ hbig)
  apply Nat.add_le_add
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h := Int.natAbs_sub_le (u*s) (v*r)
    rw [Int.natAbs_mul,Int.natAbs_mul] at h
    have hu := Nat.mul_le_mul (max_le_iff.mp huv).1 (max_le_iff.mp hrs).2
    have hv := Nat.mul_le_mul (max_le_iff.mp huv).2 (max_le_iff.mp hrs).1
    rw [show 2*M*I^2=M*(I*I+I*I) by ring]
    exact Nat.mul_le_mul_left _ (h.trans (Nat.add_le_add hu hv))
  · apply (Int.natAbs_sub_le _ _).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [add_comm E T,mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (le_max_left _ _)).trans hz))
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans hz))

private theorem detLift86 (hp : p.Prime) (hM : 0<M) (hMp : M<p)
    (hbig : 2*M*I^2+1000*h*(E+T)<p) (a b c : ZMod p) (hab : a≠0 ∨ b≠0)
    (S : Finset (Pt86 I V))
    (hl : ∀ x ∈ S, a*((M:ZMod p)*x.1.val+(E:ZMod p)*x.2.2.val)+
      b*((M:ZMod p)*x.2.1.val+(T:ZMod p)*x.2.2.val)=c)
    {x y i j : Pt86 I V} (hx : x ∈ S) (hy : y ∈ S) (he : x.2.2=y.2.2)
    (hi : i ∈ S) (hj : j ∈ S)
    (hz : (diff86 i.2.2.val j.2.2.val).natAbs * D86 x y ≤ 1000*h) :
    let u := diff86 x.1.val y.1.val
    let v := diff86 x.2.1.val y.2.1.val
    let r := diff86 i.1.val j.1.val
    let s := diff86 i.2.1.val j.2.1.val
    let z := diff86 i.2.2.val j.2.2.val
    (M:ℤ)*(u*s-v*r)+(z*u*T-z*v*E)=0 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro u v r s z
  have hn : (M : ZMod p) ≠ 0 := by
    intro he
    exact (Nat.not_le.mpr hMp) (Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff M p).mp he))
  have h1 : a*(u:ZMod p)+b*(v:ZMod p)=0 := by
    apply mul_left_cancel₀ hn
    simp only [u,v,diff86,Int.cast_sub,Int.cast_natCast]
    have hx' := hl x hx
    rw [he] at hx'
    linear_combination hx' - hl y hy
  have h2 : a*((M:ZMod p)*r+(E:ZMod p)*z)+b*((M:ZMod p)*s+(T:ZMod p)*z)=0 := by
    simp only [r,s,z,diff86,Int.cast_sub,Int.cast_natCast]
    linear_combination hl i hi - hl j hj
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) ((M:ℤ)*(u*s-v*r)+(z*u*T-z*v*E)) = 0
    simp only [map_add,map_sub,map_mul,map_natCast,Int.coe_castRingHom]
    linear_combination detField86 hab h1 h2
  · rw [Int.natAbs_natCast]
    exact detSmall86 (narrow86 x y).le (narrow86 i j).le hz hbig


private theorem collision86 (S : Finset (Pt86 I V)) {B : ℕ} (hB : 0<B) (hBI : B≤I)
    (hc : I*V ≤ S.card*(300*h)) (hV : V=100000*h^2) (hh : 46≤h)
    (f : Pt86 I V → Fin I) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (diff86 (f i).val (f j).val).natAbs < B ∧
      (diff86 i.2.2.val j.2.2.val).natAbs * B ≤ 1000*h := by
  let boxes := range (I/B+1) ×ˢ range (V*B/(1000*h)+1)
  have hc' : boxes.card < S.card := by
    simpa [boxes] using boxCount86 hB hBI hc hV hh
  let X := fun i : Pt86 I V => ((f i).val/B,i.2.2.val*B/(1000*h))
  have hm : Set.MapsTo X ↑S ↑boxes := by
    intro i _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (f i).isLt.le)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.mul_le_mul_right _ i.2.2.isLt.le)))⟩
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc' hm
  obtain ⟨he1,he2⟩ := Prod.mk.inj he
  refine ⟨i,hi,j,hj,hij,close86 hB he1,?_⟩
  have hl := close86 (by omega : 0<1000*h) he2
  unfold diff86 at hl ⊢
  rw [Nat.cast_mul,Nat.cast_mul,←sub_mul,Int.natAbs_mul, Int.natAbs_natCast] at hl
  exact hl.le

private theorem absProj86 {u v r s : ℤ} (he : u*s = v*r)
    (huv : 0<max u.natAbs v.natAbs) (hb : max u.natAbs v.natAbs ≤ max r.natAbs s.natAbs)
    (hsmall : (if v.natAbs ≤ u.natAbs then r else s).natAbs < max u.natAbs v.natAbs) :
    False := by
  have h := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_mul] at h
  split_ifs at hsmall with hdir
  · have hu : 0<u.natAbs := by omega
    have hs : s.natAbs ≤ r.natAbs :=
      Nat.le_of_mul_le_mul_left (h.le.trans (Nat.mul_le_mul_right _ hdir)) hu
    omega
  · have hv : 0<v.natAbs := by omega
    have hr : r.natAbs ≤ s.natAbs :=
      Nat.le_of_mul_le_mul_left (h.ge.trans (Nat.mul_le_mul_right _ (le_of_not_ge hdir))) hv
    omega

private theorem relationOfDet86 {u v r s z : ℤ} (hM : 0<M)
    (he : (M:ℤ)*(u*s-v*r)+(z*u*T-z*v*E)=0)
    (huv : 0<max u.natAbs v.natAbs)
    (hb : max u.natAbs v.natAbs ≤ max r.natAbs s.natAbs ∨ z≠0)
    (hsmall : (if v.natAbs ≤ u.natAbs then r else s).natAbs < max u.natAbs v.natAbs)
    (hz : z.natAbs * max u.natAbs v.natAbs ≤ 1000*h) :
    ∃ α β γ : ℤ, α*E+β*T=γ*M ∧ 0<max α.natAbs β.natAbs ∧ max α.natAbs β.natAbs ≤ 1000*h := by
  have hn : z≠0 := by
    intro hez
    have h' := hb.resolve_right (by simp [hez])
    have hm : M ≠ 0 := by omega
    simp [hez,hm] at he
    exact absProj86 (sub_eq_zero.mp he) huv h' hsmall
  refine ⟨z*v,-(z*u),u*s-v*r,?_,?_⟩
  · linear_combination -he
  · rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,max_comm,Nat.mul_max_mul_left]
    exact ⟨Nat.mul_pos (Int.natAbs_pos.mpr hn) huv,hz⟩


/-- A dense line in the projected grid forces a short integer relation.
    Choose a shortest within-level vector and project to its larger
    coordinate. Partition this coordinate and the level simultaneously
    into boxes. A collision must use different levels, and the level
    difference times the vector length is at most 1000 h. -/
theorem dense86 (hp : p.Prime) (S : Finset (Fin I × Fin I × Fin V))
    (hc : I*V ≤ S.card*(300*h)) (hI : 600*h < I)
    (hV : V=100000*h^2) (hh : 46≤h) (hM : 0<M) (hMp : M<p)
    (_hI2 : 2*I^2<p) (hbig : 2*M*I^2+1000*h*(E+T)<p)
    (a b c : ZMod p) (hab : a≠0 ∨ b≠0)
    (hl : ∀ x ∈ S, a*((M:ZMod p)*x.1.val+(E:ZMod p)*x.2.2.val)+
      b*((M:ZMod p)*x.2.1.val+(T:ZMod p)*x.2.2.val)=c) :
    ∃ α β γ : ℤ, α*E+β*T=γ*M ∧ 0<max α.natAbs β.natAbs ∧ max α.natAbs β.natAbs ≤ 1000*h := by
  obtain ⟨x,hx,y,hy,he,hB,hmin⟩ := shortest86 S hc hI hV hh
  let u := diff86 x.1.val y.1.val
  let v := diff86 x.2.1.val y.2.1.val
  let f : Pt86 I V → Fin I := fun i =>
    if v.natAbs ≤ u.natAbs then i.1 else i.2.1
  obtain ⟨i,hi,j,hj,hij,hf,hz⟩ := collision86 S hB (narrow86 x y).le hc hV hh f
  have heq := detLift86 hp hM hMp hbig a b c hab S hl hx hy he hi hj hz
  apply relationOfDet86 hM heq hB _ _ hz
  · by_cases hev : i.2.2=j.2.2
    · exact Or.inl (hmin i hi j hj hij hev)
    · right
      intro hez
      apply hev
      unfold diff86 at hez
      exact Fin.ext (by omega)
  · change (if v.natAbs ≤ u.natAbs then diff86 i.1.val j.1.val
      else diff86 i.2.1.val j.2.1.val).natAbs < D86 x y
    split_ifs with hdir <;> simpa [f,hdir] using hf

end Stage86
#print axioms Stage86.dense86
