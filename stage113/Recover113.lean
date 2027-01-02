import Model113

/-! Recover each endpoint separately, including the prime 2. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem recover113 {u v d L n Q H g : ℕ} (hu : 0<u)
    (t : Test113 u v d L n Q H (g^2)) (h : lifts113 u d n Q (g^2) n Q) :
    ∃ x y : ℕ, 0<x ∧ x<y ∧ x+1=d*g ∧ y+1=n*g ∧
      (∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) ∧ v*(y-x)=u*block95 x := by
  obtain ⟨e1,e2⟩ := (exact113 hu t).mp h
  rw [←mul_pow] at e1 e2
  have hd := t.hd
  have hLH := Nat.mul_pos t.hl t.hH
  have hg : 0<g := Nat.pos_of_ne_zero (fun he => by simpa [he] using t.hz)
  have hgn : 1<d*g := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    rw [one_pow] at this
    omega
  have hn : d<n := by rw [t.en];exact Nat.lt_add_of_pos_right (Nat.mul_pos hu t.hH)
  have hlt := Nat.mul_lt_mul_of_pos_right hn hg
  let x := d*g-1
  let y := n*g-1
  have ex : x+1=d*g := by unfold x;omega
  have ey : y+1=n*g := by unfold y;omega
  have hX : x*(x+2)=L*H := by rw [←ex] at e1;linarith only [e1]
  have hY : y*(y+2)=Q*H := by rw [←ey] at e2;linarith only [e2]
  have hgap : y=x+u*H*g := by rw [t.en,add_mul] at ey;omega
  refine ⟨x,y,by omega,by omega,ex,ey,?_,?_⟩
  · intro i hi p hp
    by_cases h1 : i=1
    · subst i
      rw [ex,ey,hp.dvd_mul,hp.dvd_mul]
      exact ⟨fun h => Or.inr (h.elim (fun h => hp.dvd_of_dvd_pow
        (t.inside p hp (Or.inl h))) id), fun h => Or.inr (h.elim (fun h => hp.dvd_of_dvd_pow
        (t.inside p hp (Or.inr h))) id)⟩
    have aux (a b : ℕ) (ha : a*(a+2)=b*H) (hb : b=L ∨ b=Q) (hpa : p∣a+i) :
        p∣u*H*g := by
      have hh : p∣a*(a+2) := by
        rcases (show i=0 ∨ i=2 by omega) with rfl|rfl
        · exact dvd_mul_of_dvd_left hpa _
        exact dvd_mul_of_dvd_right hpa _
      rw [ha] at hh
      have hH : p∣H := by
        rcases hp.dvd_mul.mp hh with h|h
        · apply t.outside p hp
          rcases hb with e|e
          · exact Or.inl (e ▸ h)
          exact Or.inr (e ▸ h)
        exact h
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hH _) _
    have ei : y+i=x+i+u*H*g := by omega
    constructor
    · intro hpi
      rw [ei]
      exact dvd_add hpi (aux x L hX (Or.inl rfl) hpi)
    intro hpi
    have hh := aux y Q hY (Or.inr rfl) hpi
    rw [ei] at hpi
    exact (Nat.dvd_add_left hh).mp hpi
  rw [hgap,Nat.add_sub_cancel_left,t.ev]
  unfold block95
  rw [show x*(x+1)*(x+2)=x*(x+2)*(x+1) by ring,hX,ex]
  ring

end Stage113
