import BridgeReverse114

/-! No match can use only exponents bounded by the prime multiplicities
of the two corresponding slope constants. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

theorem dichotomyReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    (hdiv : num112 x y 1∣u-v+(v-u)) :
    let N := num112 x y 0 * num112 x y 2
    2*(num112 x y 1)^2<N ∧ ¬N∣2*u+v := by
  intro N
  obtain ⟨g,d,n,H,L,Q,hg,hd,hdn,hH,_,_,hcn,_,_,ex,ey,en,ev,eX,eY,eQ,_,eg,_,_,hin,_⟩ :=
    supportAlt112 hx hxy hs hu hv hc he
  obtain ⟨hn',hd',hQ⟩ := bridgeReverse114 hx hxy hs hu hv hc he hg hd hH hcn ex ey ev eX eY
  have hn : n.Coprime u := by rw [hn'];exact (unitReverse114 hx hxy hs hu hv hc he (by decide)).symm
  have hi := fun p hp h => hin p hp (Or.inl h)
  have h6 := sixDual113 hx hxy hs hg ex hi
  have hun : u<n := by rw [en];exact (Nat.le_mul_of_pos_right _ hH).trans_lt (Nat.lt_add_of_pos_left hd)
  rw [←hn'] at hdiv ⊢
  have hne := (cube111 hx hxy hs hu hv he).1
  have h4 := (largeReverse114 hu hd hdn hun h6 hcn hn hne ev eg eQ hi hdiv).2
  change Q=N ∨ Q=2*N at hQ
  have hlt : 2*n^2<N := by omega
  refine ⟨hlt,?_⟩
  intro hE
  have h := (centerReverse114 hx hxy hs hu hv hc he (m:=N) (dvd_refl _)).2.1
  rw [←hn',←hd',Nat.gcd_eq_right hE] at h
  have hdv : N∣(n-d)*(2*n+d) := h ▸ Nat.gcd_dvd_left _ _
  have h1 := Nat.le_of_dvd (show 0<(n-d)*(2*n+d) by
    exact Nat.mul_pos (Nat.sub_pos_of_lt hdn) (by omega)) hdv
  have h2 := congrArg (fun z => z*(2*n+d)) (Nat.sub_add_cancel hdn.le)
  linarith only [h1,h2,hlt,Nat.zero_le (d*n),Nat.zero_le (d*d)]

theorem activeReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ i : ℕ, i≤2 ∧ ¬num112 x y i∣(if i=1 then u-v+(v-u) else 2*u+v) := by
  by_contra! h
  apply (dichotomyReverse114 hx hxy hs hu hv hc he (h 1 (by decide))).2
  exact (separate112 hx hxy hs (by decide : 0≤2) (by decide : 2≤2) (by decide)).1.mul_dvd_of_dvd_of_dvd
    (h 0 (by decide)) (h 2 (by decide))

end Stage114
