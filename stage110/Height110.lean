import Fixed109

/-! The endpoints exceed twice the prime-to-three part of E. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

theorem height110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ b N : ℕ, t+1=3^b*N ∧ 2*N<x := by
  by_cases h9 : 9∣K
  · obtain ⟨hm,_,hm10,_,_,hl,_⟩ := large108 hx hxy hs hd ht hred hX h9 hn
    let M := (t+1)/3
    refine ⟨1,M,hm,?_⟩
    change 12*M+40*M^2+2*M^3≤3*(x*(x+2)) at hl
    by_contra! hle
    linarith only [hl,Nat.pow_le_pow_left (show x+1≤2*M+1 by omega) 2,
      show 0<M^2 by unfold M;exact pow_pos (by omega) _,show 0 ≤ M^3 by positivity]
  have hev := singleEven109 hx hxy hs hd ht hred hX hk3 h9 hn
  obtain ⟨s,q,a,n,U,w,Z,hs',hq,hq3,ha,han,hK,_,hu,_,hqa,hU,he,hX'⟩ :=
    data109 hx hxy hs hd ht hred hX hk3 h9 hn
  rw [show s=1 by omega,one_mul] at he
  have htq : t+1=6*q^a+3 := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hdiv : q^a∣U-1 := by
    have hh : q^a∣q^n-3*q^a*U :=
      Nat.dvd_sub (pow_dvd_pow q (show a≤n by omega)) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    rw [add_mul,one_mul] at he
    rwa [show q^n-3*q^a*U=U-1 by omega] at hh
  have hlow := Nat.le_of_dvd (show 0<U-1 by omega) hdiv
  have h5 := (size109 hq hq3 ha han hqa hU he).1
  have hq5 := h5.trans (Nat.le_self_pow ha.ne' q)
  obtain ⟨N,hN⟩ := (show 3∣2*q^a+1 by omega)
  refine ⟨2,N,by norm_num;omega,?_⟩
  by_contra! hle
  have hh : 3*(x+1)≤4*q^a+5 := by omega
  have hh' : q^a+1≤U := by omega
  have hl := Nat.mul_le_mul_left (3*q^a) hh'
  nlinarith only [Nat.pow_le_pow_left hh 2,hX',hl,hq5,
    Nat.mul_le_mul_left (q^a) hq5]

theorem width110 {a b N E : ℕ} (h3 : ¬3∣a) (hE : E=3^b*N) (he : 0<E)
    (hl : 2*N<a) : 1<a/a.gcd (2*E) := by
  let G := a.gcd (2*E)
  have hg : G∣a := Nat.gcd_dvd_left _ _
  have hg' : G∣2*E := Nat.gcd_dvd_right _ _
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => h3 (h.trans hg))).symm
  rw [hE,mul_left_comm] at hg'
  have hn : 0<N := Nat.pos_of_mul_pos_left (a:=3^b) (by omega)
  have hb := Nat.le_of_dvd (show 0<2*N by positivity) ((hcop.pow_right b).dvd_of_dvd_mul_left hg')
  have hpos : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  by_contra! h
  change a/G≤1 at h
  have hh := Nat.mul_le_mul_left G h
  rw [Nat.mul_div_cancel' hg,mul_one] at hh
  omega
end Stage110
