import Mixed103
import GapRatio98

/-! Upper and lower multiplicity ratios forced by the height, and an
obstruction to confining all three positions to a common interval. -/
namespace Stage103
open Stage98
set_option maxHeartbeats 1500000

theorem upperLimit103 {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r<s) (h : ∀ i : ℕ, i≤2 → (y+i)^r ∣ (x+i)^s) :
    (y+2)^r < s^2*(x+2)^(s-2) := by
  have ha (i : ℕ) (hi : i≤2) : num103 x y r s i=1 := by
    unfold num103
    have := hx.trans hxy
    rw [Nat.gcd_eq_left (h i hi),Nat.div_self (by positivity)]
  have hu := (mixed103 hx hxy hr hrs.le).2.2 hrs
  rw [ha 0 (by decide),ha 1 (by decide),one_mul,one_mul] at hu
  have he := (reduction103 (x:=x) (hx.trans hxy) r s 2).2
  rw [ha 2 (by decide),mul_one] at he
  apply Nat.lt_of_mul_lt_mul_left (a:=(x+2)^2)
  calc
    _ < s^2*den103 x y r s 2*(y+2)^r := Nat.mul_lt_mul_of_pos_right hu (by positivity)
    _ = s^2*(x+2)^s := by rw [mul_assoc,mul_comm (den103 _ _ _ _ _),←he]
    _ = _ := by rw [mul_left_comm,←pow_add,show 2+(s-2)=s by omega]

private theorem lowerLimit103 {x y r t : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrt : r≤t) (h : ∀ i : ℕ, i≤2 → (x+i)^t ∣ (y+i)^r) :
    (x+1)^2*x^t < t*(t+1)*y^r := by
  have hb (i : ℕ) (hi : i≤2) : den103 x y r t i=1 := by
    unfold den103
    rw [Nat.gcd_eq_right (h i hi),Nat.div_self (by positivity)]
  have hl := (mixed103 hx hxy hr hrt).2.1
  rw [hb 1 (by decide),hb 2 (by decide),mul_one,mul_one] at hl
  have he := (reduction103 (x:=x) (hx.trans hxy) r t 0).2
  rw [hb 0 (by decide),mul_one,add_zero,add_zero] at he
  calc
    _ < t*(t+1)*num103 x y r t 0*x^t := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = _ := by rw [mul_assoc,mul_comm (num103 _ _ _ _ _),he]

theorem witness103 {a b r s : ℕ} (ha : 0<a) (hb : 0<b) (h : ¬ a^r ∣ b^s) :
    ∃ p : ℕ, p.Prime ∧ p∣a ∧ s*b.factorization p < r*a.factorization p := by
  by_contra hn
  apply h
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_pow,Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply,smul_eq_mul]
  by_contra! hlt
  have hp : p.Prime := by
    by_contra hp
    rw [Nat.factorization_eq_zero_of_not_prime a hp,mul_zero] at hlt
    omega
  have ha' : a.factorization p ≠ 0 := by
    intro he
    rw [he,mul_zero] at hlt
    omega
  exact hn ⟨p,hp,Nat.dvd_of_factorization_pos ha',hlt⟩

/-- A sufficiently large upper entry forces a ratio above s/r. -/
theorem highJump103 {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : 0<r) (hrs : r<s) (hh : s^2*(x+2)^(s-2) ≤ (y+2)^r) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      s*(x+i).factorization p < r*(y+i).factorization p := by
  by_contra hn
  apply not_lt_of_ge hh
  apply upperLimit103 hx hxy hr hrs
  intro i hi
  by_contra hd
  obtain ⟨p,hp,hp',h⟩ := witness103 (by omega) (by omega) hd
  exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr hp',h⟩

/-- A sufficiently small upper entry forces a ratio below t/r. -/
theorem lowJump103 {x y r t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : 0<r) (hrt : r≤t) (hl : t*(t+1)*y^r ≤ (x+1)^2*x^t) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣y+i ∧
      r*(y+i).factorization p < t*(x+i).factorization p := by
  by_contra hn
  apply not_lt_of_ge hl
  apply lowerLimit103 hx hxy hr hrt
  intro i hi
  by_contra hd
  obtain ⟨p,hp,hp',h⟩ := witness103 (by omega) (by omega) hd
  exact hn ⟨i,p,hi,hp,(hs i hi p hp).mp hp',h⟩

/-- With r=1 these two strict inequalities separate the multiplicity
ratios by more than three. The two occurrences may lie in one slot. -/
theorem jumps103 {x y n : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hn : 2≤n)
    (hh : (n+2)^2*(x+2)^n ≤ y+2) (hl : (n-1)*n*y ≤ (x+1)^2*x^(n-1)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧
      (n+2)*(x+i).factorization p < (y+i).factorization p ∧
      (y+j).factorization q < (n-1)*(x+j).factorization q := by
  obtain ⟨i,p,hi,hp,hd,hu⟩ := highJump103 hx hxy hs (by decide : 0<1)
    (by omega : 1<n+2) (by simpa using hh)
  obtain ⟨j,q,hj,hq,he,hv⟩ := lowJump103 hx hxy hs (by decide : 0<1)
    (by omega : 1≤n-1) (by rw [show n-1+1=n by omega,pow_one]; exact hl)
  rw [one_mul] at hu hv
  exact ⟨i,j,p,q,hi,hj,hp,hq,hd,(hs j hj q hq).mpr he,hu,hv⟩

private theorem endpointRatio103 {x t : ℕ} (hx : 0<x) (ht : 4*t≤x+2) :
    (x+2)^t ≤ 2*x^t := by
  have ht' : 4*(t:ℚ)≤x+2 := by exact_mod_cast ht
  have h : (0:ℚ)<x := by exact_mod_cast hx
  let a := (x:ℚ)/(x+2)
  have ha : 0<a := by unfold a; positivity
  have hb := one_add_mul_le_pow (by linarith : -2≤a-1) t
  rw [show 1+(a-1)=a by ring] at hb
  have hl : (1:ℚ)/2 ≤ 1 + (t:ℚ)*(a-1) := by
    unfold a
    field_simp
    linarith
  have hh := hl.trans hb
  unfold a at hh
  rw [div_pow,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm] at hh
  exact_mod_cast hh

/-- Without any height condition on y or any assumption on supports,
an interval of length three for the scaled ratios cannot work
simultaneously at the three positions when x is large enough. -/
theorem band103 {x y r t : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrt : r≤t)
    (hl : ∀ i : ℕ, i≤2 → (x+i)^t ∣ (y+i)^r)
    (hh : ∀ i : ℕ, i≤2 → (y+i)^r ∣ (x+i)^(t+3)) :
    x < 2*(t+3)^4 := by
  by_contra! h
  have ht : 4*t≤x+2 := by
    have hc : (t+3)^2 ≤ (t+3)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hhi := upperLimit103 hx hxy hr (by omega : r<t+3) hh
  rw [show t+3-2=t+1 by omega,pow_succ] at hhi
  have hy : y^r ≤ (t+3)^2*(2*x^t*(x+2)) :=
    (Nat.pow_le_pow_left (by omega : y≤y+2) _).trans (hhi.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (endpointRatio103 hx ht))))
  have he : t*(t+1)≤(t+3)^2 := by nlinarith
  apply not_lt_of_ge _ (lowerLimit103 hx hxy hr hrt hl)
  calc
    _ ≤ (t+3)^2*((t+3)^2*(2*x^t*(x+2))) := Nat.mul_le_mul he hy
    _ = 2*(t+3)^4*(x+2)*x^t := by ring
    _ ≤ x*(x+2)*x^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

end Stage103
