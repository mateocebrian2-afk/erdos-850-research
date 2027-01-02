import Cube111

/-! The two inputs below are explicitly external. They are integer
specializations of Theorems 2.1 and 2.3 of Bérczes, Evertse and Győry
(2013), with degree 2 over Q and only the infinite place.
The algebraic reductions in cube111, power111 and model111 need neither. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

set_option exponentiation.threshold 4096

def heightInput111 : Prop :=
  ∀ u v c X r L : ℕ, 0<u → 0<v → 0<c → 0<X → 0<r → u≠v →
    u≤L → v≤L → c≤L → u*X^2+v=c*r^3+u →
      Nat.log 2 X ≤ 2*12^3024*L^576

def exponentInput111 : Prop :=
  ∀ J K c X R b L : ℕ, 0<J → 0<K → 0<c → 0<X → 1<R → 3≤b →
    J≤L → K≤L → c≤L → J*X^2=c*R^b+K →
      b≤40^80*L^22

/-- All matches, for any representation u/v of the normalized difference. -/
theorem effective111 (hbeg : heightInput111) {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) :
    Nat.log 2 (x+1) ≤ 2*12^3024*(max (max u v) (v*(u-v+(v-u))^2))^576 := by
  obtain ⟨hne,c,r,hc,hr,hd,heq⟩ := cube111 hx hxy hs hu hv he
  have hD : 0<u-v+(v-u) := by omega
  exact hbeg u v c (x+1) r _ hu hv hc (by omega) hr hne
    ((le_max_left u v).trans (le_max_left _ _)) ((le_max_right u v).trans (le_max_left _ _))
    ((Nat.le_of_dvd (by positivity) hd).trans (le_max_right _ _)) heq

theorem model111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let B := (y+1)/(x+1)
    let G := B.gcd K
    2≤K ∧ 0<J ∧ J≤2*K ∧ (x+1)^2<B ∧
      ∃ c R b : ℕ, 0<c ∧ c≤2*K ∧ 1<R ∧ R^2≤K ∧ 4≤b ∧
        B=G*R^b ∧ J*(x+1)^2=c*R^b+K := by
  intro B G
  obtain ⟨hj,_,_,p,hp,hpk,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hk2 := hp.two_le.trans (Nat.le_of_dvd hk hpk)
  obtain ⟨B',hb,hB,he,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  have hbe : B=B' := by unfold B;rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  subst B'
  obtain ⟨s,hs0,hs2,hjs,heq⟩ : ∃ s : ℕ, 0<s ∧ s≤2 ∧ J=K+s ∧ s*B+K=J*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h] at he
      exact ⟨1,by decide,by decide,h',by linarith only [he,h']⟩
    rw [h] at he
    exact ⟨2,by decide,le_rfl,h',by omega⟩
  have hxB : (x+1)^2<B := by
    rw [hjs,add_mul] at heq
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow (by decide : 2≠0)
      (by omega : 1<x+1)) hk
    exact Nat.lt_of_mul_lt_mul_left (show s*(x+1)^2<s*B by omega)
  obtain ⟨R,a,b,hR,ha,hab,heH,heN,hH,_⟩ := power111 hx hxy hs hd ht hred hn
  change B/G=R^b at heN
  have heB : B=G*R^b := by rw [←heN,Nat.mul_div_cancel' (Nat.gcd_dvd_left B K)]
  have hG : 0<G := Nat.gcd_pos_of_pos_right _ hk
  have hh : G≤K := Nat.gcd_le_right _ hk
  refine ⟨hk2,by omega,by omega,hxB,s*G,R,b,by positivity,Nat.mul_le_mul hs2 hh,hR,?_,
    by omega,heB,?_⟩
  · rw [heH] at hH
    exact (Nat.pow_le_pow_left (Nat.le_self_pow ha.ne' R) 2).trans (Nat.le_of_dvd hk hH)
  rw [←heq,heB,←mul_assoc]

theorem rankHeight111 (hbeg : exponentInput111) {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let B := (y+1)/(x+1)
    let L := 40^80*(2*K)^22
    (x+1)^4<B^2 ∧ B^2≤K^(L+2) ∧
      ∃ R b : ℕ, 1<R ∧ R^2≤K ∧ 4≤b ∧ b≤L ∧ B=B.gcd K*R^b := by
  intro B L
  obtain ⟨hk,hj,hj2,hxb,c,R,b,hc,hc2,hR,hR2,hb,he,heq⟩ :=
    model111 hx hxy hs hd ht hred hn
  have hbl : b≤L := hbeg J K c (x+1) R b (2*K) hj (by omega) hc (by omega)
    hR (by omega) hj2 (by omega) hc2 heq
  change (x+1)^2<B at hxb
  change B=B.gcd K*R^b at he
  refine ⟨by rw [show (4:ℕ)=2*2 by decide,pow_mul];exact Nat.pow_lt_pow_left hxb (by decide),
    ?_,R,b,hR,hR2,hb,hbl,he⟩
  calc
    B^2 = (B.gcd K)^2*(R^2)^b := by
      conv => lhs;rw [he,mul_pow,←pow_mul,mul_comm b,pow_mul]
    _ ≤ K^2*K^b := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.gcd_le_right _ (by omega)) 2)
      (Nat.pow_le_pow_left hR2 b)
    _ ≤ K^(L+2) := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

end Stage111
