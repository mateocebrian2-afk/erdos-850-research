import BandParity106

/-! Two norm divisibilities for the remaining width-three band on the
left. Their moduli are independent of the two matched starting values. -/
namespace Stage106
open Stage98
set_option maxHeartbeats 1500000

private theorem linParity106 (X : ℤ) (n : ℕ) :
    (1-X)^n ≡ 1-n*X [ZMOD X^2] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply (ih.mul_right _).trans
    rw [Int.modEq_iff_dvd]
    push_cast
    exact ⟨-(n:ℤ),by ring⟩

private theorem centerMod106 {x y b d : ℤ} {r n : ℕ}
    (hx : 0 < x) (hb : x=b*(b+1)) (he : (-y)^r=(-x)^n*b^3)
    (hd : d∣x+1) (hm : (x+1)*d∣y+1) : d∣(n:ℤ)^2+3*n+3 := by
  let X := x+1
  have hh : X*d∣X^2 := by rw [pow_two]; exact mul_dvd_mul (dvd_refl X) hd
  have hy : -y ≡ 1 [ZMOD X*d] := by
    rw [Int.modEq_iff_dvd,show 1- -y=y+1 by ring]
    exact hm
  have ha := linParity106 X n
  rw [show 1-X= -x by unfold X; ring] at ha
  have h0 := (hy.pow r).symm
  rw [one_pow,he] at h0
  have h1 := (h0.trans ((ha.of_dvd hh).mul_right (b^3))).dvd
  have h2 : X*d∣X^2*((n:ℤ)*(b-1)) := dvd_mul_of_dvd_left hh _
  have h3 := dvd_add h1 h2
  rw [show (1-(n:ℤ)*X)*b^3-1+X^2*(n*(b-1))=X*(b-1-n) by unfold X; rw [hb]; ring] at h3
  have h4 := Int.dvd_of_mul_dvd_mul_left (show X≠0 by unfold X; omega) h3
  rw [show (n:ℤ)^2+3*n+3 = (x+1)+(b-1-n)*(-b-2-n) by rw [hb]; ring]
  exact dvd_add hd (dvd_mul_of_dvd_left h4 _)

private theorem sideMod106 {x y b : ℤ} {d r n : ℕ} (hn : r<n)
    (hb : x=b*(b+1)) (he : (-y)^r=(-x)^n*b^3)
    (h1 : (d:ℤ)∣x+2) (h2 : (d:ℤ)∣y+2) (ho : d.Coprime 2) :
    (d:ℤ)∣8*((2:ℤ)^(n-r))^2-5*2^(n-r)+1 := by
  let T := (2:ℤ)^(n-r)
  have hy : -y ≡ 2 [ZMOD d] := by
    rw [Int.modEq_iff_dvd,show 2- -y=y+2 by ring]
    exact h2
  have hx : -x ≡ 2 [ZMOD d] := by
    rw [Int.modEq_iff_dvd,show 2- -x=x+2 by ring]
    exact h1
  have h0 := (hy.pow r).symm
  rw [he] at h0
  have hv := h0.trans ((hx.pow n).mul_right (b^3))
  rw [show (2:ℤ)^n=2^r*T by unfold T; rw [←pow_add,Nat.add_sub_of_le hn.le],mul_assoc] at hv
  have ha : (d:ℤ)∣T*b^3-1 := by
    have hh := hv.dvd
    rw [show 2^r*(T*b^3)-(2:ℤ)^r=2^r*(T*b^3-1) by ring] at hh
    rw [←Int.natAbs_dvd_natAbs] at hh ⊢
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hh ⊢
    exact (ho.pow_right r).dvd_of_dvd_mul_left hh
  have hz : (d:ℤ)∣T*(2-b)-1 := by
    rw [show T*(2-b)-1=(T*b^3-1)-(x+2)*(T*(b-1)) by rw [hb]; ring]
    exact dvd_sub ha (dvd_mul_of_dvd_left h1 _)
  change (d:ℤ)∣8*T^2-5*T+1
  rw [show 8*T^2-5*T+1=(T*(2-b)-1)*(T*(b+3)-1)+(x+2)*T^2 by rw [hb]; ring]
  exact dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_left h1 _)

theorem leftNorm106 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (hr : 0<r) (hl : x^n∣y^r) (hu : y^r∣x^(n+3)) :
    r<n ∧ (x+1).gcd ((y+1)/(x+1)) ∣ n^2+3*n+3 ∧
    ∀ d : ℕ, d∣x+2 → d∣y+2 → d.Coprime 2 →
      (d:ℤ) ∣ 8*((2:ℤ)^(n-r))^2-5*2^(n-r)+1 := by
  obtain ⟨hn,b,hb,he⟩ := leftBand106 hx hxy hs hc hr hl hu
  refine ⟨hn,?_,?_⟩
  · let d := (x+1).gcd ((y+1)/(x+1))
    have hd : d∣x+1 := Nat.gcd_dvd_left _ _
    have hm : (x+1)*d∣y+1 := by
      have hh := mul_dvd_mul (dvd_refl (x+1)) (Nat.gcd_dvd_right (x+1) ((y+1)/(x+1)))
      rwa [Nat.mul_div_cancel' hc] at hh
    have hh := centerMod106 (d:=d) (by omega) hb he (by exact_mod_cast hd) (by exact_mod_cast hm)
    exact_mod_cast hh
  intro d h1 h2 ho
  exact sideMod106 hn hb he (by exact_mod_cast h1) (by exact_mod_cast h2) ho

end Stage106
