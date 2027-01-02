import LiftEdge108

/-! The two signed endpoint expansions have a common first correction. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2400000

private theorem combineEdge108 {p r m n : ℕ} {a : ℤ}
    (hc : p.Coprime r) (hp : (p:ℤ)^m∣a) (hr : (r:ℤ)^n∣a) :
    (p:ℤ)^m*(r:ℤ)^n∣a := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
  apply (hc.pow m n).mul_dvd_of_dvd_of_dvd
  · simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hp
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hr

theorem pairEdge108 {x y t G U V p r : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hE : t+1=G*U) (hH : x*(x+2)=G*V)
    (hp : rise106 x y 0 p 4) (hr : rise106 x y 2 r 4) (hne : p≠r) :
    let a := x.factorization p
    let b := (x+2).factorization r
    let H : ℤ := x*(x+2)
    let F : ℤ := 4*(U:ℤ)-3*V
    (p:ℤ)^a*(r:ℤ)^b ∣ F ∧
    (p:ℤ)^(2*a)*(r:ℤ)^(2*b) ∣ 2*F+H*(8*(U:ℤ)-V) := by
  have he : 2*y=2*x+t*(x*(x+1)*(x+2)) := by unfold block95 at ht;omega
  have he' : 2*(y:ℤ)=2*x+t*(x*(x+1)*(x+2)) := by exact_mod_cast he
  have hu : (t:ℤ)*V=U*(x*(x+2):ℤ)-V := by
    have hu' : t*V+V=U*(x*(x+2)) := by rw [hH]; linarith only [congrArg (· * V) hE]
    exact sub_eq_of_eq_add (by exact_mod_cast hu'.symm) |>.symm
  have hz : 2*(V:ℤ)*y=2*V*x+(U*(x*(x+2):ℤ)-V)*(x*(x+1)*(x+2)) := by
    rw [←hu]
    linarith only [congrArg ((V:ℤ)* ·) he']
  have hv := hp.2.2
  simp only [Nat.add_zero] at hv
  obtain ⟨hp1,hp2⟩ := rowLiftEdge108 (U:=U) (V:=V) (z:=(x:ℤ)) hx
    (show 0<y by omega) hp.1 hv rfl (Or.inl (by linarith only [hz]))
  obtain ⟨hr1,hr2⟩ := rowLiftEdge108 (U:=U) (V:=V) (z:=-((x:ℤ)+2)) (show 0<x+2 by omega)
    (show 0<y+2 by omega) hr.1 hr.2.2 (by push_cast;ring) (Or.inr (by push_cast;linarith only [hz]))
  have hc := (Nat.coprime_primes hp.1 hr.1).mpr hne
  refine ⟨combineEdge108 hc hp1 hr1,?_⟩
  rw [show (x:ℤ)^2+2*x=x*(x+2) by ring] at hp2
  rw [show (-((x:ℤ)+2))^2+2*(-((x:ℤ)+2))=x*(x+2) by ring] at hr2
  exact combineEdge108 hc hp2 hr2

end Stage108
