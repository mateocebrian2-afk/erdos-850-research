import PowerFixed107

/-! Exact endpoint support tests, with the factor two tracked at
the unique endpoint divisible by four. -/
namespace Stage107
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1400000

theorem sideFixed107 {z n d t s : ℕ} (hs : s.Prime)
    (he : 2*n=2*(t+1)+t*z*d) (hz : s∣n → s∣z) (h4 : 2∣n → 4∣z) :
    s∣n ↔ s∣z ∧ s∣t+1 ∧ (s=2 → 4∣z) := by
  constructor
  · intro hn
    have ha := hz hn
    refine ⟨ha,?_,fun h => h4 (h ▸ hn)⟩
    by_cases h : s=2
    · subst s
      have hh : 4∣2*n := mul_dvd_mul (dvd_refl 2) hn
      rw [he] at hh
      have hb := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h4 hn) t) d)).mp hh
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hb
    have hh := dvd_mul_of_dvd_right hn 2
    rw [he] at hh
    have hb := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha t) d)).mp hh
    exact ((Nat.coprime_primes hs Nat.prime_two).mpr h).dvd_of_dvd_mul_left hb
  rintro ⟨ha,hb,hc⟩
  by_cases h : s=2
  · subst s
    have h' : 2*2∣2*n := by
      rw [he]
      exact dvd_add (mul_dvd_mul (dvd_refl 2) hb)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hc rfl) t) d)
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h'
  apply ((Nat.coprime_primes hs Nat.prime_two).mpr h).dvd_of_dvd_mul_left
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hb 2)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha t) d)

theorem supportFixed107 {x y a b t : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ha : y=x*a) (hb : y+2=(x+2)*b)
    (he : 2*(y-x)=t*block95 x) :
    2*a=2+t*(x+1)*(x+2) ∧ 2*b=2+t*x*(x+1) ∧ a.Coprime b ∧
    ∀ s : ℕ, s.Prime →
      (s∣a ↔ s∣x ∧ s∣t+1 ∧ (s=2 → 4∣x)) ∧
      (s∣b ↔ s∣x+2 ∧ s∣t+1 ∧ (s=2 → 4∣x+2)) := by
  have he' : 2*y=2*x+t*(x*(x+1)*(x+2)) := by unfold block95 at he;omega
  have hh : 2*a=2+t*(x+1)*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [he',ha]
  have hk : 2*b=2+t*x*(x+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+2 by omega)
    linarith only [he',hb]
  have hl (s : ℕ) (hs : s.Prime) (hd : s∣a) : s∣x :=
    (hm 0 (by decide) s hs).mpr (show s∣y from by rw [ha];exact dvd_mul_of_dvd_right hd _)
  have hr (s : ℕ) (hs : s.Prime) (hd : s∣b) : s∣x+2 :=
    (hm 2 (by decide) s hs).mpr (by rw [hb];exact dvd_mul_of_dvd_right hd _)
  have h4a (h : 2∣a) : 4∣y := by
    rw [ha]; exact mul_dvd_mul (hl 2 Nat.prime_two h) h
  have h4b (h : 2∣b) : 4∣y+2 := by
    rw [hb];exact mul_dvd_mul (hr 2 Nat.prime_two h) h
  refine ⟨hh,hk,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro s hs h1 h2
    have ht := (Nat.dvd_add_right (hl s hs h1)).mp (hr s hs h2)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp ht
    have := h4a h1
    have := h4b h2
    omega
  intro s hs
  constructor
  · refine sideFixed107 (t:=t) (d:=x+3) hs (by linarith only [hh]) (hl s hs) ?_
    intro h
    have := hl 2 Nat.prime_two h
    have := h4a h
    by_contra ht
    have hd := dvd_mul_of_dvd_left (show 4∣x+2 by omega) b
    rw [←hb] at hd
    omega
  refine sideFixed107 (t:=t) (d:=x-1) hs ?_ (hr s hs) ?_
  · have h' : x-1+1=x := by omega
    linarith only [hk,congrArg (t*(x+2)* ·) h']
  intro h
  have := hr 2 Nat.prime_two h
  have := h4b h
  by_contra ht
  have hd := dvd_mul_of_dvd_left (show 4∣x by omega) a
  rw [←ha] at hd
  omega

end Stage107
