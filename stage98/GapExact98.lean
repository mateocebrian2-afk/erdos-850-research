import GapRatio98

namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1800000

private theorem slot {n d C G : ℕ} (h : d<n)
    (hc : Nat.Coprime d n) (hg : 0<G) (hd : C∣n-d)
    (ht : contained98 (n*d) (C*G)) :
    same98 (G*d) (G*n) ∧ part95 (G*n) (G*d) 1=n ∧ part95 (G*d) (G*n) 1=d := by
  constructor
  · intro p hp
    have hu (hv : p∣n*d) : p∣G := by
      rcases hp.dvd_mul.mp (ht p hp hv) with he|he
      · have hh : p∣n-d := he.trans hd
        have hn : p∣n := (hp.dvd_mul.mp hv).elim id (fun a =>
          (Nat.dvd_sub_iff_left h.le a).mp hh)
        exact (hp.ne_one (Nat.eq_one_of_dvd_coprimes hc
          ((Nat.dvd_sub_iff_right h.le hn).mp hh) hn)).elim
      exact he
    constructor
    · intro hd'
      exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp hd').elim id (fun h => hu (dvd_mul_of_dvd_right h _))) _
    intro hn
    exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp hn).elim id (fun h => hu (dvd_mul_of_dvd_left h _))) _
  have he : Nat.gcd (G*d) (G*n)=G := by
    rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
  unfold part95
  rw [pow_one,pow_one,Nat.gcd_comm (G*n),he,Nat.mul_div_cancel_left _ hg,Nat.mul_div_cancel_left _ hg]
  exact ⟨rfl,rfl⟩

private theorem third {x y C : ℕ} (h0 : same98 x y) (hd : C∣y-x) (hxy : x<y)
    (ht : contained98 ((C*(x+2))*(C*(y+2))) (2*C)) :
    same98 (x+2) (y+2) := by
  intro p hp
  by_cases he : p=2
  · subst p
    have := h0 2 Nat.prime_two
    omega
  have hh (h : p∣(C*(x+2))*(C*(y+2))) : p∣y-x :=
    ((hp.dvd_mul.mp (ht p hp h)).resolve_left
      (fun hh => he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh))).trans hd
  constructor
  · intro h
    have := hh (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    rw [show y+2=x+2+(y-x) by omega]
    exact dvd_add h this
  intro h
  have := hh (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
  rw [show x+2=y+2-(y-x) by omega]
  exact Nat.dvd_sub h this

theorem sufficient98 {n d u v : ℕ} (hd : 0<d) (hn : d<n)
    (hu : v<u) (h1 : Nat.Coprime d n) (h2 : Nat.Coprime v u)
    (test : ratioTest98 n d u v) :
    let G := (u-v)/det98 n d u v
    realized98 (G*d) (G*n) n d u v := by
  let C := det98 n d u v
  let G := (u-v)/C
  let T := (n-d)/C
  obtain ⟨hp,hm,hh,h0,hv,hz⟩ := test
  have he : C*G = u-v := Nat.mul_div_cancel' hh
  have hf : C*T = n-d := Nat.mul_div_cancel' hm
  have hg : 0<G := Nat.pos_of_mul_pos_left (show 0<C*G by rw [he]; omega)
  have ht : 0<T := Nat.pos_of_mul_pos_left (show 0<C*T by rw [hf]; omega)
  have hx : 0<G*d := Nat.mul_pos hg hd
  have hxy := Nat.mul_lt_mul_of_pos_left hn hg
  have hc : C + u*d = n*v := Nat.sub_add_cancel
    (show u*d ≤ n*v by unfold det98 at hp; omega)
  have hx1 : G*d+1=T*v := by
    apply Nat.mul_left_cancel hp
    change C*(G*d+1)=C*(T*v)
    rw [mul_add,mul_one,←mul_assoc,←mul_assoc,he,hf]
    nlinarith only [hc,congrArg (· * d) (Nat.sub_add_cancel hu.le),
      congrArg (· * v) (Nat.sub_add_cancel hn.le)]
  have hy1 : G*n+1=T*u := by
    apply Nat.mul_left_cancel hp
    change C*(G*n+1)=C*(T*u)
    rw [mul_add,mul_one,←mul_assoc,←mul_assoc,he,hf]
    nlinarith only [hc,congrArg (· * n) (Nat.sub_add_cancel hu.le),
      congrArg (· * u) (Nat.sub_add_cancel hn.le)]
  obtain ⟨hs,hn',hd'⟩ := slot hn h1 hg hm (by rw [he]; exact h0)
  obtain ⟨ht',hu',hv'⟩ := slot hu h2 ht hh (by rw [hf]; exact hv)
  have hgap : C∣G*n-G*d := by
    rw [←Nat.mul_sub]
    exact dvd_mul_of_dvd_right hm _
  have hh0 : C*(G*d+2)=d*(u-v)+2*C := by rw [←he]; ring
  have hh1 : C*(G*n+2)=n*(u-v)+2*C := by rw [←he]; ring
  have hs2 := third hs hgap hxy (by rw [hh0,hh1]; exact hz)
  change realized98 (G*d) (G*n) n d u v
  unfold realized98
  rw [hx1,hy1]
  exact ⟨hx,hxy,hs,ht',hs2,hn',hd',hu',hv'⟩

theorem exactRatio98 {n d u v : ℕ} (hd : 0<d) (hn : d<n)
    (hu : v<u) (h1 : Nat.Coprime d n) (h2 : Nat.Coprime v u) :
    ratioTest98 n d u v ↔ ∃ x y : ℕ, realized98 x y n d u v := by
  constructor
  · intro h
    exact ⟨_,_,sufficient98 hd hn hu h1 h2 h⟩
  rintro ⟨x,y,h⟩
  exact necessary98 h

end Stage98
