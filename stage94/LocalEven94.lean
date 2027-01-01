import Even91

/-! Local formulas for the normalized quotient in the case E = 4. -/
namespace Stage94
open Stage90 Stage91
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private theorem combine {x y k q t : ℤ} (hy : y ≠ 0) (hk : 4*x^5 = y*k)
    (A B C D : ℤ)
    (he : q*(y*t)^3 = 4*4^3*(x^15*A + x^10*y*B + x^5*y^2*C + y^3*D)) :
    q*t^3 = 4*(k^3*A + 4*k^2*B + 4^2*k*C + 4^3*D) := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hy)
  calc
    _ = q*(y*t)^3 := by ring
    _ = _ := he
    _ = 4*((4*x^5)^3*A + 4*(4*x^5)^2*y*B + 4^2*(4*x^5)*y^2*C + 4^3*y^3*D) := by ring
    _ = _ := by rw [hk]; ring

private def normEnd (x y k q : ℤ) := q*((y+1)*(y+2))^3 - 4*(
    k^3*(-13*x^2 - 221*x - 748) +
    4*k^2*(-6460*x^4 - 61880*x^3 - 198016*x^2 - 334152*x - 233376) +
    4^2*k*(14280*x^8 + 185640*x^7 + 897260*x^6 + 3014440*x^5 + 8070920*x^4 + 18378360*x^3 + 31155696*x^2 + 32078592*x + 16039296) +
    4^3*(437580*x^10 - 364650*x^9*y + 2917200*x^9 - 3281850*x^8*y + 8848840*x^8 - 15315300*x^7*y + 9529520*x^7 + 1392300*x^6*y^2 - 38984400*x^6*y - 13242320*x^6 + 8353800*x^5*y^2 - 51484160*x^5*y - 46781280*x^5 + 20420400*x^4*y^2 - 27227200*x^4*y - 49008960*x^4 + 994500*x^3*y^3 + 31956600*x^3*y^2 + 22824880*x^3*y - 8592480*x^3 - 2065500*x^2*y^4 - 11475000*x^2*y^3 - 3801200*x^2*y^2 + 4479840*x^2*y - 1233792*x^2 + 1893375*x*y^5 + 11016000*x*y^4 + 23470200*x*y^3 + 29158400*x*y^2 + 19408560*x*y + 4582656*x + 1893375*y^5 + 12489000*y^4 + 31792200*y^3 + 40178080*y^2 + 25161840*y + 6179328))

private theorem atEnd {x y k q : ℤ} (hy : y ≠ 0) (hk : 4*x^5 = y*k)
    (he : q*(y*((y+1)*(y+2)))^3 = 4*4^3*growthForm90 (x+1) (y+1)) :
    normEnd x y k q = 0 := by
  unfold normEnd
  apply sub_eq_zero.mpr
  apply combine hy hk
  rw [he]
  unfold growthForm90
  ring

private theorem parityEnd {x y k q : ℤ} (hx : 4∣x) (hy : 4∣y)
    (h : normEnd x y k q = 0) : 2∣q := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  unfold normEnd at h
  ring_nf at h
  omega

private theorem nineEnd {x y k : ℤ} (hx : 3∣x) (hy : 3∣y)
    (h : normEnd x y k 2 = 0) :
    ∃ a : ℤ, x = 3*a ∧ (9:ℤ) ∣ 16-4*(k^3*(3*a-1)+12*k^2) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨a,rfl,?_⟩
  have hh : (9:ℤ) ∣ 16-4*(k^3*(3*a-1)+12*k^2)-normEnd (3*a) (3*b) k 2 := by
    unfold normEnd
    ring_nf
    omega
  rw [h,sub_zero] at hh
  exact hh

private def normMid (x y k q : ℤ) := q*((y-1)*(y+1))^3 - 4*(
    k^3*(1020 - 13*x^2) +
    4*k^2*(-6460*x^4 + 18564*x^2 + 291720) +
    4^2*k*(14280*x^8 - 216580*x^6 - 1166880*x^4 - 350064*x^2) +
    4^3*(437580*x^10 - 364650*x^9*y + 2285140*x^8 - 2187900*x^7*y + 1392300*x^6*y^2 + 742560*x^6 - 1361360*x^5*y - 464100*x^4*y^2 + 1113840*x^4 + 994500*x^3*y^3 - 1219920*x^3*y - 2065500*x^2*y^4 + 3573400*x^2*y^2 - 1454112*x^2 + 1893375*x*y^5 - 3610800*x*y^3 + 1709520*x*y - 592500*y^4 + 1163280*y^2 - 570240))

private theorem atMid {x y k q : ℤ} (hy : y ≠ 0) (hk : 4*x^5 = y*k)
    (he : q*(y*((y-1)*(y+1)))^3 = 4*4^3*growthForm90 x y) :
    normMid x y k q = 0 := by
  unfold normMid
  apply sub_eq_zero.mpr
  apply combine hy hk
  rw [he]
  unfold growthForm90
  ring

private theorem parityMid {x y k q : ℤ} (hx : 4∣x) (hy : 4∣y)
    (h : normMid x y k q = 0) : 2∣q := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  unfold normMid at h
  ring_nf at h
  omega

private theorem nineMid {x y k : ℤ} (hx : 3∣x) (hy : 3∣y)
    (h : normMid x y k 2 = 0) :
    False := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  unfold normMid at h
  ring_nf at h
  omega

private theorem residue {a k : ℤ} (h : (9:ℤ) ∣ 16-4*(k^3*(3*a-1)+12*k^2)) :
    3∣a ∧ ¬3∣k := by
  have t := Int.emod_eq_zero_of_dvd h
  rw [Int.sub_emod,Int.mul_emod,Int.add_emod,Int.mul_emod (k^3), Int.mul_emod 12,
      show k^3=k^2*k by ring,Int.mul_emod (k^2) k,
      show k^2=k*k by ring,Int.mul_emod k k] at t
  have hh : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨
      k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh] at t <;> norm_num at t <;> omega

private theorem liftEnd {x y k : ℤ} (hx : 3∣x) (hy : 3∣y) (hk : 4*x^5 = y*k)
    (h : normEnd x y k 2 = 0) : (3:ℤ)^10∣y := by
  obtain ⟨a,ha,hm⟩ := nineEnd hx hy h
  obtain ⟨⟨b,hb⟩,hn⟩ := residue hm
  have hd : (3:ℤ)^10∣y*k := by
    refine ⟨4*b^5,?_⟩
    rw [←hk,ha,hb]
    ring
  have hc : Nat.Coprime (3^10) k.natAbs := by
    apply Nat.Coprime.pow_left
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hz
    exact hn (Int.natAbs_dvd_natAbs.mp hz)
  have he := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow,Int.natAbs_mul] at he
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow]
  exact hc.dvd_of_dvd_mul_right he

private theorem localAt {x y i : ℕ} (hy : 0<y) (hi : i≤2)
    (hd : y+i ∣ 4*(x+i)^5) {q : ℤ}
    (H : q*((y:ℤ)*(y+1)*(y+2))^3 = 4*4^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)) :
    (4∣x+i → 4∣y+i → 2∣q) ∧ (q=2 → 3∣x+i → 3∣y+i → 3^10∣y+i) := by
  have d : (y:ℤ)+i ∣ 4*((x:ℤ)+i)^5 := by exact_mod_cast hd
  obtain ⟨k,hk⟩ := d
  have hy0 : 0 < (y:ℤ)+i := by omega
  have h4 {a : ℕ} {n : ℕ} (h : n∣a+i) : (n:ℤ)∣(a:ℤ)+i := by exact_mod_cast h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · have hh : normEnd ((x:ℤ)+↑(0:ℕ)) ((y:ℤ)+↑(0:ℕ)) k q = 0 := by
      apply atEnd hy0.ne' hk
      simp only [Nat.cast_zero,add_zero]
      rw [←H]
      ring
    constructor
    · exact fun a b => parityEnd (h4 a) (h4 b) hh
    · intro h a b
      subst q
      have := liftEnd (h4 a) (h4 b) hk hh
      exact_mod_cast this
  · have hh : normMid ((x:ℤ)+↑(1:ℕ)) ((y:ℤ)+↑(1:ℕ)) k q = 0 := by
      apply atMid hy0.ne' hk
      simp only [Nat.cast_one]
      rw [←H]
      ring
    constructor
    · exact fun a b => parityMid (h4 a) (h4 b) hh
    · intro h a b
      subst q
      exact False.elim (nineMid (h4 a) (h4 b) hh)
  · have hk' : 4*(-((x:ℤ)+↑(2:ℕ)))^5 = -((y:ℤ)+↑(2:ℕ))*k := by
      rw [neg_mul, ←hk]
      ring
    have hh : normEnd (-((x:ℤ)+↑(2:ℕ))) (-((y:ℤ)+↑(2:ℕ))) k q = 0 := by
      apply atEnd (neg_ne_zero.mpr hy0.ne') hk'
      have hn (a b : ℤ) : growthForm90 (-a) (-b) = -growthForm90 a b := by
        unfold growthForm90
        ring
      rw [show -((x:ℤ)+↑(2:ℕ))+1 = -((x:ℤ)+1) by ring,
        show -((y:ℤ)+↑(2:ℕ))+1 = -((y:ℤ)+1) by ring,
        hn, mul_neg, ←H]
      ring
    constructor
    · exact fun a b => parityEnd (dvd_neg.mpr (h4 a)) (dvd_neg.mpr (h4 b)) hh
    · intro h a b
      subst q
      have := dvd_neg.mp (liftEnd (dvd_neg.mpr (h4 a)) (dvd_neg.mpr (h4 b)) hk' hh)
      exact_mod_cast this

private theorem scalar4 {X Y J f : ℤ} (hx : 2^27 ≤ X) (hxy : X^2 ≤ Y)
    (hJ : 0 < J) (hf : 0 < f) (hu : Y*f < 1893375*X*J)
    (hd : J ∣ 4*(4^3*f)) :
    ∃ q : ℤ, 0 < q ∧ q < 4 ∧ q*J = 4*4^3*f := by
  have hx0 : 0 ≤ X := by omega
  have hy0 : 0 ≤ Y := (sq_nonneg _).trans hxy
  have hlim : 4*(4^3*f) < 4*J := by
    have hbound : 4*4^3*1893375*X ≤ 4*Y := by
      linarith only [hxy,hx0,mul_le_mul_of_nonneg_right hx hx0]
    apply lt_of_mul_lt_mul_left _ hy0
    linarith only [hu,mul_le_mul_of_nonneg_right hbound hJ.le]
  obtain ⟨q,hq⟩ := hd
  have hpos : 0 < J*q := by rw [← hq]; positivity
  rw [hq,mul_comm (4:ℤ)] at hlim
  have hq0 : 0 < q := by
    by_contra! h
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hJ.le h)
  exact ⟨q,hq0,lt_of_mul_lt_mul_left hlim hJ.le,by rw [mul_comm q,←hq,mul_assoc]⟩

/-- For E = 4, parity forces the integer quotient to equal 2. At the position
    divisible by 3 this implies that the lower entry is divisible by 9
    and the upper entry by 3^10. -/
theorem liftFour94 {x y i : ℕ} (hx : 2^27 ≤ x+1) (hxy : (x+1)^2 ≤ y+1)
    (hd : ∀ j : ℕ, j≤2 → y+j ∣ 4*(x+j)^5)
    (h2 : 2∣y → 2∣x) (h3 : ∀ j : ℕ, j≤2 → 3∣y+j → 3∣x+j)
    (hi : i≤2) (hx4 : 4∣x+i) (hy4 : 4∣y+i) :
    ∃ j : ℕ, j≤2 ∧ 3^10∣y+j := by
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hxy' : ((x:ℤ)+1)^2 ≤ y+1 := by exact_mod_cast hxy
  have hy : 0 < y := by nlinarith
  have hy' : (0:ℤ) < y := by omega
  let f := growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)
  let J := ((y:ℤ)*(y+1)*(y+2))^3
  have hJ : 0 < J := by unfold J; positivity
  have hf : 0 < f := positiveForm90 hx' hxy'
  have hu := boundForm90 hx' hxy'
  rw [show (y:ℤ)+1-1=y by ring,show (y:ℤ)+1+1=y+2 by ring] at hu
  change ((y:ℤ)+1)*f < 1893375*((x:ℤ)+1)*J at hu
  have d : J ∣ 4*(4^3*f) := by simpa using joinFour91 hy hd h2
  obtain ⟨q,hq,hq',he⟩ := scalar4 (by exact_mod_cast hx) hxy' hJ hf hu d
  have hp := (localAt hy hi (hd i hi) he).1 hx4 hy4
  have hq2 : q=2 := by omega
  have ex : ∃ j : ℕ, j≤2 ∧ 3∣y+j := by
    rcases (show 3∣y ∨ 3∣y+1 ∨ 3∣y+2 by omega) with a|a|a
    · exact ⟨0,by decide,a⟩
    · exact ⟨1,by decide,a⟩
    exact ⟨2,by decide,a⟩
  obtain ⟨j,hj,h⟩ := ex
  exact ⟨j,hj,(localAt hy hj (hd j hj) he).2 hq2 (h3 j hj h) h⟩
end Stage94
#print axioms Stage94.liftFour94
