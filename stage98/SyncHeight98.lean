import SyncPack98

/-! Block height amplifies the spacing from three partial rows.
No restriction on multiplicities or the number of primes is used. -/
namespace Stage98
open Stage95 Stage97
set_option maxHeartbeats 1500000

private theorem upperD {z y : ℕ} (_hz : 0<z) (hzy : z<y) :
    z*(z+1)*(z+2) ≤ tail95 z y 1 * (2*(y-z)) := by
  have hg := Nat.le_of_dvd (show 0<2*(y-z) by omega) (massGap95 hzy)
  have := Nat.mul_le_mul_left (tail95 z y 1) hg
  rw [splitGap95] at this
  exact this

/-- h bounds the part of the denominator product not yet assigned.
Even if the modulus does not reach y, the larger candidate sharing the partial
rows must be below a quadratic threshold. -/
theorem height98 {x z y F u v h : ℕ} (hx : 0<x) (hxz : x<z) (hzy : z<y)
    (hu : y-x=F*u) (hv : y-z=F*v) (hf : 2∣F)
    {c : ℕ → ℕ} (hc : rows98 y F u c) (hd : rows98 y F v c)
    (hcap : tail95 z y 1 ≤ size98 c * h) :
    F*size98 c<z ∧ F*(z+1)*(z+2)<2*(y-z)*h := by
  have hz := hx.trans hxz
  have hdiv := (spacing98 hx hxz hzy hu hv hf hc hd).2
  have hl := Nat.le_of_dvd (show 0<z-x by omega) hdiv
  have hlt : F*size98 c<z := by omega
  refine ⟨hlt,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=size98 c)
  calc
    size98 c * (F*(z+1)*(z+2)) = F*size98 c*(z+1)*(z+2) := by ring
    _ < z*(z+1)*(z+2) := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hlt (by omega)) (by omega)
    _ ≤ tail95 z y 1 * (2*(y-z)) := upperD hz hzy
    _ ≤ size98 c*h*(2*(y-z)) := Nat.mul_le_mul_right _ hcap
    _ = size98 c*(2*(y-z)*h) := by ring

/-- The bound uses only the known divisor F, the chosen three moduli c,
the upper start and an upper bound h for the omitted drops. -/
theorem uniqueRows98 {x z y F u v h : ℕ} (hx : 0<x) (hxy : x<y)
    (hz : 0<z) (hzy : z<y) (hu : y-x=F*u) (hv : y-z=F*v) (hf : 2∣F)
    {c : ℕ → ℕ} (hc : rows98 y F u c) (hd : rows98 y F v c)
    (hcapx : tail95 x y 1 ≤ size98 c * h) (hcapz : tail95 z y 1 ≤ size98 c * h)
    (hbig : 2*y*h ≤ F*(F*size98 c+2)*(F*size98 c+3) + 2*(F*size98 c+1)*h) :
    x=z ∧ u=v := by
  have small {w : ℕ} (hw : w≤y) (hl : F*size98 c<w)
      (hm : F*(w+1)*(w+2)<2*(y-w)*h) : False := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left F (show F*size98 c+2≤w+1 by omega))
      (show F*size98 c+3≤w+2 by omega)
    have h2 := Nat.mul_le_mul_right h (Nat.mul_le_mul_left 2 (show F*size98 c+1≤w by omega))
    rw [Nat.mul_sub,Nat.sub_mul] at hm
    omega
  have he : x=z := by
    rcases lt_trichotomy x z with he|he|he
    · obtain ⟨h1,h2⟩ := height98 hx he hzy hu hv hf hc hd hcapz
      exact (small hzy.le h1 h2).elim
    · exact he
    · obtain ⟨h1,h2⟩ := height98 hz he hxy hv hu hf hd hc hcapx
      exact (small hxy.le h1 h2).elim
  have hp : 0<F := Nat.pos_of_mul_pos_right (show 0<F*u by omega)
  exact ⟨he,Nat.mul_left_cancel hp (by omega)⟩

/-- All three reduced denominators at the larger lower start divide
the corresponding denominators at the smaller start only in the
small-height region. -/
theorem comparable98 {x z y F : ℕ} (hx : 0<x) (hxz : x<z) (hzy : z<y)
    (hu : F∣y-x) (hv : F∣y-z) (hf : 2∣F)
    (h : ∀ i : ℕ, i≤2 → part95 (z+i) (y+i) 1 ∣ part95 (x+i) (y+i) 1) :
    F*(z+1)*(z+2)<2*(y-z) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  let c (i : ℕ) := part95 (z+i) (y+i) 1
  have hc : rows98 y F u c := dropRows98 hx (hxz.trans hzy) hu h
  have hd : rows98 y F v c := dropRows98 (hx.trans hxz) hzy hv (fun i _ => dvd_refl _)
  have hcap : tail95 z y 1 ≤ size98 c*1 := by rw [mul_one]; exact le_rfl
  simpa only [mul_one] using (height98 hx hxz hzy hu hv hf hc hd hcap).2

end Stage98
