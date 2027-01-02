import SizeThree110
import CheckedThree109

/-! The central factor whose multiplicities are unchanged contains
almost four fifths of the logarithmic height, up to logarithmic losses. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2200000

theorem massThree110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let X := x+1
    let M := (t+1)/3
    let L := Nat.log 2 (8*X^3)
    let W := X.gcd (K^X)
    let F := X/W
    1<F ∧ W*F=X ∧ F.Coprime K ∧
    (∀ p : ℕ, p.Prime → p∣F → (y+1).factorization p=X.factorization p) ∧
    W≤2*(M-1)*L^2 ∧ X≤2*(M-1)*L^2*F ∧
    (224532838≤M → X^4<81*(2*F*L^2)^5) := by
  intro X M L W F
  have hX : 0<X := by dsimp [X];omega
  have hK : 0<K := by
    obtain ⟨_,_,_,p,hp,hpk,hpe⟩ := privatePrime107 hx hxy hs hd ht hred
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  obtain ⟨hw,hdw,he,hsW,hfk⟩ := supportThree110 hX hK
  change W*F=X at he
  change F.Coprime K at hfk
  have hF : 1<F := by
    obtain ⟨p,hp,hpx,hpk,_⟩ := unchangedThree109 hx hxy hs hd ht hred h3 h9 hn
    have hpf : p∣F := (hp.dvd_mul.mp (show p∣W*F by rw [he];exact hpx)).resolve_left
      (fun h => hpk (hsW p hp h))
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (a:=W) (by omega)) hpf)
  have hbound := (sizeThree110 hx hxy hs hd ht hred h3 h9 hn).1 W hdw hsW
  change W≤2*(M-1)*L^2 at hbound
  have hxbound := Nat.mul_le_mul_right F hbound
  rw [he] at hxbound
  refine ⟨hF,he,hfk,?_,hbound,hxbound,?_⟩
  · intro p hp hpf
    obtain ⟨B,hb,hb',heb,hbs⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
    obtain ⟨s,hse⟩ : ∃ s : ℕ, s*B+K=J*(x+1)^2 := by
      rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
      · rw [h] at heb
        exact ⟨1,by linarith only [heb,h']⟩
      rw [h] at heb
      exact ⟨2,by omega⟩
    have hpb : ¬p∣B := by
      intro h
      have hpk : p∣K := by
        apply (Nat.dvd_add_right (dvd_mul_of_dvd_right h s)).mp
        rw [hse]
        exact dvd_mul_of_dvd_right (dvd_pow (hbs p hp h) (by decide)) _
      have hh := Nat.dvd_gcd hpf hpk
      rw [hfk.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    rw [hb',Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb,add_zero]
  intro hl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h10⟩ :=
    large108 hx hxy hs hd ht hred h3 h9 hn
  have hlt : M^10<6561*(x*(x+2)) := (h10 hl).2
  have hm : M^5<81*X := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    unfold X
    linarith only [hlt]
  have hx' : X≤M*(2*F*L^2) := by
    linarith only [hxbound,Nat.mul_le_mul_right (F*L^2) (Nat.sub_le M 1)]
  have he' := Nat.pow_le_pow_left hx' 5
  rw [mul_pow] at he'
  have ht' : 0<(2*F*L^2)^5 := pow_pos (Nat.pos_of_mul_pos_left (a:=M) (hX.trans_le hx')) _
  apply Nat.lt_of_mul_lt_mul_left (a:=X)
  linarith only [he',Nat.mul_lt_mul_of_pos_right hm ht']
end Stage110
