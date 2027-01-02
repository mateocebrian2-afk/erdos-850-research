import SideCost104

/-! A simultaneous cost for all decreases supported on the gap.
The two endpoint valuations at 2 may move in opposite directions,
but their common factor in the gap is then exactly 2. -/
namespace Stage104
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

private theorem slotCost104 {a b p : ℕ} (hp : p.Prime) (hd : p∣tail95 a b 1) :
    ∃ i : ℕ, i≤2 ∧ p∣part95 (a+i) (b+i) 1 := by
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with hu|hu
    · exact ⟨0,by decide,hu⟩
    exact ⟨1,by decide,hu⟩
  exact ⟨2,by decide,h⟩

private theorem slDvd104 (a b : ℕ) : part95 a b 1 ∣ a :=
  ⟨_,(reduce98 a b).1.symm.trans (mul_comm _ _)⟩

theorem crossing104 {x y p : ℕ} (hx : 0<x) (hxy : x<y)
    (hp : p.Prime) (hu : p∣tail95 x y 1) (hv : p∣tail95 y x 1)
    (hd : p∣y-x) : p=2 ∧ ¬4∣y-x := by
  obtain ⟨i,hi,hu'⟩ := slotCost104 hp hu
  obtain ⟨j,hj,hv'⟩ := slotCost104 hp hv
  have hne : i ≠ j := by
    rintro rfl
    have hc := (reducedPos98 (show 0<x+i by omega) (by omega : x+i<y+i)).2.2
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu' hv')
  have ha := hu'.trans (slDvd104 _ _)
  have hb := hv'.trans (slDvd104 _ _)
  have ha' : p∣y+i := by
    rw [show y+i=x+i+(y-x) by omega]
    exact dvd_add ha hd
  have hb' : p∣x+j := by
    rw [show x+j=y+j-(y-x) by omega]
    exact Nat.dvd_sub hb hd
  have hp2 : p=2 := by
    have := hp.two_le
    rcases lt_or_gt_of_ne hne with h|h
    · have h1 := Nat.dvd_sub hb ha'
      rw [show y+j-(y+i)=j-i by omega] at h1
      have := Nat.le_of_dvd (show 0<j-i by omega) h1
      omega
    have h1 := Nat.dvd_sub ha' hb
    rw [show y+i-(y+j)=i-j by omega] at h1
    have := Nat.le_of_dvd (show 0 < i-j by omega) h1
    omega
  subst p
  have h4 := mul_dvd_mul (Nat.dvd_gcd ha ha') hu'
  have k4 := mul_dvd_mul (Nat.dvd_gcd hb hb') hv'
  rw [(reduce98 _ _).1] at h4 k4
  omega

theorem costCommon104 {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    (Nat.gcd (tail95 x y 1) (y-x)).gcd (tail95 y x 1) ∣ 2 := by
  let d := Nat.gcd (tail95 x y 1) (y-x)
  let g := d.gcd (tail95 y x 1)
  have hx' : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (tailPos95 hx _ _))
  have hg : g ∣ y-x := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hs (p : ℕ) (hp : p.Prime) (hd : p∣g) : p=2 ∧ ¬4∣y-x :=
    crossing104 hx hxy hp ((hd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _))
      (hd.trans (Nat.gcd_dvd_right _ _)) (hd.trans hg)
  change g∣2
  rcases eq_or_lt_of_le (show 1≤g by omega) with h|h
  · rw [←h]; exact one_dvd _
  obtain ⟨k,hk,h'⟩ := pureSupport98 h (fun p hp hd => (hs p hp hd).1)
  have h2 := (hs 2 Nat.prime_two (by rw [h']; exact dvd_pow_self _ hk.ne')).2
  have he : k=1 := by
    by_contra! hne
    exact h2 ((show 4∣g by rw [h']; exact pow_dvd_pow 2 (by omega : 2≤k)).trans hg)
  rw [h',he,pow_one]

private theorem joinAll104 {H T K C : ℕ} (hc : 0<C) (hk : 0<K) (h1 : H∣K)
    (h2 : T∣K) (hg : H.gcd T∣C) : H*T ≤ C*K := by
  rw [←Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (Nat.le_of_dvd hc hg) (Nat.le_of_dvd hk (Nat.lcm_dvd h1 h2))

private theorem powAll104 {a b : ℕ} (k : ℕ) (h : a.gcd b ∣ 2) :
    (a^k).gcd b ∣ 2^k := by
  rw [Nat.gcd_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (mul_dvd_mul ih (by rwa [Nat.gcd_comm]))

theorem allCost104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (Nat.gcd (tail95 x y 1) (y-x))^2 < 8*tail95 y x 3 := by
  let d := Nat.gcd (tail95 x y 1) (y-x)
  let N := tail95 y x 1
  let S := tail95 y x 3
  let G := Nat.gcd N ((y-x)^2)
  have he : 2∣y-x := by
    have := upperRadMod96 (hx.trans hxy)
    rw [hm]
    exact dvd_mul_of_dvd_right (by omega : 2∣upperRad95 y) _
  have hn : S*G=N := collapse95 (δ:=y-x) (hx.trans hxy) hx (Or.inr (by omega)) (by omega) 2
  have hu : d∣y-x := Nat.gcd_dvd_right _ _
  have hv := costCommon104 hx hxy
  have h2 : (d^2).gcd G ∣ 4 :=
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ G)
      ((Nat.gcd_dvd_right _ G).trans (Nat.gcd_dvd_left _ _))).trans (powAll104 2 hv)
  have hp := Nat.sub_pos_of_lt hxy
  have hh : d^2 * G ≤ 4*(y-x)^2 :=
    joinAll104 (by decide) (by positivity) (pow_dvd_pow_of_dvd hu 2) (Nat.gcd_dvd_right _ _) h2
  have hflip : mass95 y x = mass95 x y := by
    unfold mass95
    rw [Nat.gcd_comm y x, Nat.gcd_comm (y+1), Nat.gcd_comm (y+2)]
  have hQ : N*mass95 x y = block95 y := by rw [←hflip]; exact splitGap95 y x
  have hB := Nat.le_of_dvd (show 0<2*(y-x) by positivity) (massGap95 hxy)
  have hC : (y-x)^3 < block95 y := by
    have h := Nat.pow_lt_pow_left (by omega : y-x<y) (by decide : 3≠0)
    unfold block95
    nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=block95 y)
  calc
    d^2 * block95 y = S*(d^2*G)*mass95 x y := by rw [←hQ,←hn]; ring
    _ ≤ S*(4*(y-x)^2)*(2*(y-x)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hB
    _ = 8*S*(y-x)^3 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hC (Nat.mul_pos (by decide) (tailPos95 (by omega) _ _))


end Stage104
