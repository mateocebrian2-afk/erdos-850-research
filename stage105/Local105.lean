import Together105

/-! Detect the entire odd overlap, including prime powers, without
assuming support inclusion. The right side uses just one aligned pair. -/
namespace Stage105
open Stage95 Stage96
set_option maxHeartbeats 1700000

def weight105 (i : ℕ) := if i=1 then 1 else 4

private theorem complementary105 {x y i d : ℕ} (hi : i≤2)
    (hd : d∣x+i) (ho : d.Coprime 2) :
    ∃ B, product105 x y = common105 x y i * B ∧ d.Coprime B := by
  have hc (j : ℕ) (hj : j≤2) (hne : i≠j) : d.Coprime (common105 x y j) := by
    have hh : d.Coprime (x+j) := by
      apply Nat.coprime_of_dvd
      intro p hp hpd hpj
      have hpi := hpd.trans hd
      have h2 : p∣2 := by
        rcases lt_or_gt_of_ne hne with h|h
        · have hv := Nat.dvd_sub hpj hpi
          rcases (show x+j-(x+i)=1 ∨ x+j-(x+i)=2 by omega) with he|he <;> rw [he] at hv
          · exact (hp.not_dvd_one hv).elim
          exact hv
        have hv := Nat.dvd_sub hpi hpj
        rcases (show x+i-(x+j)=1 ∨ x+i-(x+j)=2 by omega) with he|he <;> rw [he] at hv
        · exact (hp.not_dvd_one hv).elim
        exact hv
      have h := Nat.dvd_gcd hpd h2
      rw [ho.gcd_eq_one] at h
      exact hp.not_dvd_one h
    exact (hh.pow_right 3).of_dvd_right (Nat.gcd_dvd_right _ _)
  unfold product105
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact ⟨common105 x y 1*common105 x y 2,by rw [mul_assoc],(hc 1 (by decide) (by decide)).mul_right (hc 2 (by decide) (by decide))⟩
  · exact ⟨common105 x y 0*common105 x y 2,by rw [mul_comm (common105 x y 0),mul_assoc],
      (hc 0 (by decide) (by decide)).mul_right (hc 2 (by decide) (by decide))⟩
  exact ⟨common105 x y 0*common105 x y 1,by rw [mul_comm],(hc 0 (by decide) (by decide)).mul_right (hc 1 (by decide) (by decide))⟩

private theorem localForm105 {x y i d : ℕ} (hx : 6≤x)
    (hi : i≤2) (hd : d∣x+i) :
    let M := common105 x y i * d
    M∣form105 (x+1) (y+1) ↔ M∣5*(x+i)^3+weight105 i*(y+i) := by
  let M := common105 x y i*d
  have ha : M∣(x+i)^4 := by
    rw [show (x+i)^4=(x+i)^3*(x+i) by ring]
    exact mul_dvd_mul (Nat.gcd_dvd_right _ _) hd
  have hb : M∣(y+i)*(x+i) := mul_dvd_mul (Nat.gcd_dvd_left _ _) hd
  have he : form105 (x+1) (y+1)+(5*(x+1)^3+(y+1))=(x+1)^5+5*(x+1)^2*(y+1) := by
    unfold form105
    apply Nat.sub_add_cancel
    have hh : 5*(x+1)^3≤(x+1)^5 := by
      rw [show (x+1)^5= (x+1)^2*(x+1)^3 by ring]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact Nat.add_le_add hh (Nat.le_mul_of_pos_left _ (by positivity))
  dsimp only
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · simp only [Nat.add_zero,weight105,if_neg (by decide : (0:ℕ)≠1)] at *
    have hh : form105 (x+1) (y+1)=x^4*(x+5)+y*x*(5*x+10)+(5*x^3+4*y) := by linarith only [he]
    rw [hh]
    exact Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
  · simp only [weight105,if_true,one_mul]
    have hh : form105 (x+1) (y+1)+(5*(x+1)^3+(y+1)) =
        (x+1)^4*(x+1)+(y+1)*(x+1)*(5*(x+1)) := by linarith only [he]
    have h : M∣form105 (x+1) (y+1)+(5*(x+1)^3+(y+1)) := hh.symm ▸
      dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
    exact ⟨fun h' => (Nat.dvd_add_right h').mp h,fun h' => (Nat.dvd_add_left h').mp h⟩
  simp only [weight105,if_neg (by decide : (2:ℕ)≠1)]
  have hh : form105 (x+1) (y+1)+((x+2)^4*5+(y+2)*(x+2)*10)=
    (x+2)^4*(x+2)+(y+2)*(x+2)*(5*(x+2))+(5*(x+2)^3+4*(y+2)) := by linarith only [he]
  have h1 := dvd_add (dvd_mul_of_dvd_left ha 5) (dvd_mul_of_dvd_left hb 10)
  have h2 := dvd_add (dvd_mul_of_dvd_left ha (x+2)) (dvd_mul_of_dvd_left hb (5*(x+2)))
  rw [←Nat.dvd_add_left h1,hh,Nat.dvd_add_right h2]

theorem localTest105 {x y c i d : ℕ} (hx : 6≤x) (hxy : x<y)
    (hc : block95 y*c=edge96 x * tail95 y x 3 * form105 (x+1) (y+1))
    (hi : i≤2) (hd : d∣x+i) (ho : d.Coprime 2) :
    d∣c ↔ common105 x y i*d ∣ 5*(x+i)^3+weight105 i*(y+i) := by
  have hp : 0<common105 x y i := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨B,hB,hcop⟩ := complementary105 hi hd ho
  have he := reduced105 (by omega) hc
  rw [hB,mul_assoc] at he
  have ht := localForm105 (y:=y) hx hi hd
  dsimp only at ht
  rw [←ht]
  constructor
  · intro h
    have hm : common105 x y i*d ∣ edge96 x * form105 (x+1) (y+1) := by
      rw [←he]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right h B)
    have hg : common105 x y i∣form105 (x+1) (y+1) := by
      obtain ⟨h',_,hf⟩ := factorLift105 hx hxy hi
      rw [hf]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    obtain ⟨v,hv⟩ := hg
    rw [hv,mul_left_comm] at hm
    rw [hv]
    exact mul_dvd_mul (dvd_refl _) ((ho.of_dvd_right (Nat.gcd_dvd_right x 2)).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left hp hm))
  intro h
  have hm := dvd_mul_of_dvd_right h (edge96 x)
  rw [←he] at hm
  exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hp hm)

/-- Local sharpness at the center. The two endpoints fail the match condition. -/
theorem centerExample105 :
    block95 685 * 581 = edge96 13 * tail95 685 13 3 * form105 14 686 ∧
    7∣581 ∧ 14=2*7 ∧ 686=2*7^3 ∧ ¬13∣685 ∧ ¬5∣687 := by
  decide
end Stage105
