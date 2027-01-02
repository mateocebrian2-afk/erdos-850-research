import GapFree109
namespace Stage109
set_option maxHeartbeats 1800000

theorem boundFree109 {x t G U V m D Q : ℕ} (hx : 6≤x) (ht : 2<t)
    (hu : 0<U) (hD : 0<D) (hE : t+1=G*U) (hH : x*(x+2)=G*V)
    (hm : U+3*V=(x+1)*m) (hq : 2≤Q) (hqm : Q∣m) (hqx : Q∣x+1)
    (hc : U.Coprime V) (hs : U≤D ∨ ∃ W : ℕ, 3∣W ∧ 3∣G ∧ W∣U ∧ U≤D*W ∧ W≤x+3 ∧
      (W∣x-1 ∨ W∣x+3)) :
    1<D ∧ Q<3*D ∧ ((3∣x+1 ∨ ¬3∣t+1) →
      x+1<9*D^2 ∨ (t=3*(x+1)+2 ∧ Q=3 ∧ 3∣x+1)) := by
  have hmp : 0<m := Nat.pos_of_mul_pos_left (a:=x+1) (by rw [←hm];omega)
  have hqm' := Nat.le_of_dvd hmp hqm
  have hgm : 3*(x+1)<G*m := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x+1)
    linarith only [hE,hH,ht,congrArg (G* ·) hm]
  let d := G*m-3*(x+1)
  have hd : 0<d := by unfold d;omega
  have hm' : G*m=3*(x+1)+d := by unfold d;omega
  have hgu : G*U=d*(x+1)+3 := by
    linarith only [hH,congrArg (G* ·) hm,congrArg ((x+1)* ·) hm']
  rcases hs with h|⟨W,hw3,hg3,hwu,huw,hwx,hside⟩
  · have hm3 : m<3*U := by
      apply Nat.lt_of_mul_lt_mul_left (a:=G)
      nlinarith [Nat.mul_le_mul_right (3*x+2) hd]
    have h2 : 1<D := by
      by_contra! h1
      have hU : U=1 := by omega
      have hm2 : m=2 := by omega
      rw [hU,mul_one] at hgu
      rw [hm2] at hm'
      have hd1 : d=1 := by
        by_contra! hne
        nlinarith [Nat.mul_le_mul_right (2*x+1) (show 2≤d by omega)]
      rw [hd1] at hgu hm'
      omega
    exact ⟨h2,by omega,fun _ => gapFree109 hD hE hm hq hqm hqx (by omega) hm3 hc hm' hgu h⟩
  have h3x : ¬3∣x+1 := by
    rcases hside with h|h <;> have := hw3.trans h <;> omega
  have h3m : 3∣m :=
    (Nat.prime_three.dvd_mul.mp (show 3∣(x+1)*m by
      rw [←hm];exact dvd_add (hw3.trans hwu) (dvd_mul_right _ _))).resolve_left h3x
  have h3d : 3∣d := (Nat.dvd_add_right (dvd_mul_right _ (x+1))).mp
    (by rw [←hm'];exact dvd_mul_of_dvd_left hg3 m)
  obtain ⟨e,he⟩ := h3d
  have he0 : 0<e := by omega
  have he1 : W∣e*(x+1)+1 := by
    obtain ⟨g,hg⟩ := hg3
    have hg' : g*U=e*(x+1)+1 := by
      rw [hg,he] at hgu
      linarith only [hgu]
    rw [←hg']
    exact dvd_mul_of_dvd_right hwu _
  have hwd : W≤d := by
    rcases hside with h|h
    · have h' : W∣2*e+1 := by
        apply (Nat.dvd_add_right (dvd_mul_of_dvd_right h e)).mp
        rw [show e*(x-1)+(2*e+1)=e*(x+1)+1 by
          linarith only [congrArg (e* ·) (show x-1+2=x+1 by omega)]]
        exact he1
      have := Nat.le_of_dvd (by omega) h'
      omega
    have h' := Nat.dvd_sub (dvd_mul_of_dvd_right h e) he1
    rw [show e*(x+3)-(e*(x+1)+1)=2*e-1 by
      rw [show e*(x+3)=e*(x+1)+2*e by ring];omega] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  have hgD : x+1<G*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    linarith only [hgu,Nat.mul_le_mul_left G (huw.trans (Nat.mul_le_mul_left D hwd))]
  have hv : V<D*(x+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=G)
    linarith only [hH,Nat.mul_lt_mul_of_pos_right hgD (show 0<x+1 by omega)]
  have hm5 : m<5*D := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x+1)
    linarith only [hm,huw.trans (Nat.mul_le_mul_left D hwx),hv,
      Nat.mul_le_mul_left D (show 2≤x by omega),hD]
  have h3Q : 3*Q∣m :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => h3x (h.trans hqx))).mul_dvd_of_dvd_of_dvd h3m hqm
  have := Nat.le_of_dvd hmp h3Q
  have h3E : 3∣t+1 := by rw [hE];exact dvd_mul_of_dvd_left hg3 _
  exact ⟨by omega,by omega,by omega⟩
end Stage109
