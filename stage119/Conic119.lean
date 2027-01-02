import Skolem118

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

open Polynomial

def conic119 {K : Type*} [CommRing K] (A B D x y : K) :=
  (x-y)^2 + A*x + B*y + D

/-- All three pair equations follow using the same two identities. -/
theorem pairs119 {K : Type*} [CommRing K] {a b c u v : K}
    (hs : a+c = 2*b+2*u) (hp : a*c=b^2+u*b+u*v) :
    conic119 (-2*u) u (u*v) a b = 0 ∧
    conic119 (-2*u) u (u*v) c b = 0 ∧
    conic119 (-2*u) (-2*u) (4*u*v) a c = 0 := by
  unfold conic119
  refine ⟨?_,?_,?_⟩
  · linear_combination a*hs - hp
  · linear_combination c*hs - hp
  · linear_combination (a+c+2*b)*hs - 4*hp

theorem param119 {K : Type*} [CommRing K] {A B D x y : K}
    (hq : conic119 A B D x y = 0) :
    (x-y)^2 - B*(x-y) + D = -(A+B)*x ∧
    (x-y)^2 + A*(x-y) + D = -(A+B)*y := by
  unfold conic119 at hq
  constructor <;> linear_combination hq

noncomputable def par119 {K : Type*} [CommRing K] (B D : K) : K[X] :=
  X^2 + C B*X + C D

theorem degPar119 {K : Type*} [Field K] (B D : K) : (par119 B D).natDegree = 2 := by
  unfold par119
  compute_degree!

theorem rootCount119 {K : Type*} [Field K] {F : K[X]} {n : ℕ}
    (hd : F.natDegree = n) (hn : 0<n) :
    ∃ T : Finset K, T.card ≤ n ∧ ∀ x : K, F.eval x = 0 → x∈T := by
  classical
  have hf : F≠0 := by
    rintro rfl
    simp at hd
    omega
  exact ⟨F.roots.toFinset, F.roots.toFinset_card_le.trans ((card_roots' F).trans hd.le),
    fun x he => Multiset.mem_toFinset.mpr ((mem_roots hf).mpr he)⟩

end Stage119
