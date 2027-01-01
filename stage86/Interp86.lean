import Orbit86
import Common86
import Dense86
import Params86
namespace Stage86
open Finset MvPolynomial Stage85
set_option maxHeartbeats 1500000
variable {p d M E T h K I V W : ℕ}

/-- A polynomial of degree < K vanishing on a sumset of a large set
    forces a line containing more than one K-th of that set. -/
theorem sumLine86 {ι : Type} [Fintype ι] (hp : p.Prime) (hk : K≤p)
    (z : ι → Fin 2 → ZMod p) (hinj : Function.Injective z) (hz : ∃ t, z t = 0)
    (hc : K^2 < Fintype.card ι)
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f ≠ 0) (hd : f.totalDegree < K)
    (hv : ∀ i j, eval (z i + z j) f = 0) :
    ∃ S : Finset ι, Fintype.card ι < K*S.card ∧
      ∃ a b c : ZMod p, (a≠0 ∨ b≠0) ∧ ∀ i ∈ S, a*z i 0+b*z i 1=c := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg,hdeg,⟨x,hx⟩,ht⟩ := common86 z hinj hz hc hf hd hv
  obtain ⟨S,hS,hper⟩ := many86 z hc hf hd hg ht
  have hn : ∃ y, eval y g ≠ 0 := by
    by_contra! h
    apply hg.ne_zero
    apply eq_zero_of_eval_eq_zero _ _ g h
    apply restrictTotalDegree_le_restrictDegree
    rw [mem_restrictTotalDegree, ZMod.card]
    omega
  obtain ⟨y,hy⟩ := hn
  have hne : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hS))
  exact ⟨S,hS,orbit86 (fun v => eval v g = 0) x y hx hy S hne z hper⟩

def Short86 (M E T h : ℕ) : Prop :=
  ∃ α β γ : ℤ, α*E+β*T=γ*M ∧ 0<max α.natAbs β.natAbs ∧ max α.natAbs β.natAbs ≤ 1000*h

abbrev Grid86 (I V : ℕ) := Fin I × Fin I × Fin V

def point86 (p M E T : ℕ) (i : Grid86 I V) : Fin 2 → ZMod p :=
  ![↑(M*i.1.val+E*i.2.2.val), ↑(M*i.2.1.val+T*i.2.2.val)]


/-- The sumset of the projected grid separates polynomials, unless
    the exponents satisfy the short integer relation. -/
theorem interpolate86 (H : Narrow85 p d M E T)
    (P : Params86 p d M E T h K I V W) (hh : h=⌈Real.log d⌉₊)
    (hv : V=100000*h^2) (hn : ¬Short86 M E T h)
    (f : MvPolynomial (Fin 2) (ZMod p)) (hd : f.totalDegree<K)
    (hf : ∀ i j : Grid86 I V, eval (point86 p M E T i + point86 p M E T j) f=0) :
    f=0 := by
  by_contra ht
  have hi := P.imin
  have hmin := P.hmin
  have hz : ∃ t : Grid86 I V, point86 p M E T t = 0 := by
    refine ⟨(⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by rw [hv]; have : 0<h := (by omega); positivity⟩),?_⟩
    ext i
    fin_cases i <;> simp [point86]
  have hinj : Function.Injective (point86 (I:=I) (V:=V) p M E T) := by
    intro x y he
    apply planeNodes85 H (hv.trans (by rw [hh])) P.hx P.hy
    exact Prod.ext (congrFun he 0) (congrFun he 1)
  have hc : Fintype.card (Grid86 I V) = I^2*V := by
    simp [Grid86,sq,mul_assoc]
  obtain ⟨S,hs,a,b,c,hab,hl⟩ := sumLine86 H.hp P.kmax.le _ hinj hz
    (by rw [hc];exact P.card) ht hd hf
  rw [hc] at hs
  have hb : I*V ≤ S.card*(300*h) := by
    apply le_of_mul_le_mul_left _ (show 0<I by omega)
    rw [←mul_assoc,←sq]
    exact hs.le.trans ((Nat.mul_le_mul_right S.card P.kmul).trans_eq (by ring))
  have hi2 : 2*I^2<p := by
    have := P.big
    have := H.hm
    nlinarith
  apply hn
  apply dense86 H.hp S hb hi hv hmin H.hm P.mmax hi2 P.big a b c hab
  intro i hi
  simpa [point86] using hl i hi

end Stage86
#print axioms Stage86.sumLine86
#print axioms Stage86.interpolate86
