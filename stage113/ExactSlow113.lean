import MainSlow113
import DualAlt112

/-! No height cutoff: the actual central numerator is a divisor of 4(v-u).
The two complementary quotients control the fifth power of the outer loss. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem exactSlow113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hslow : y+1∣4*(x+1)^3) :
    ∃ d n g L H r t : ℕ, 0<d ∧ d<n ∧ 0<g ∧ 0<L ∧ 0<H ∧ 0<r ∧ 0<t ∧
      d.Coprime n ∧ d.Coprime L ∧ x+1=d*g ∧ y+1=n*g ∧
      v=d*L ∧ x*(x+2)=L*H ∧ n=d+u*H ∧
      4*g^2=n*r ∧ 4*(v-u)=n*t ∧ d^3*r=4+t*H ∧ 4*L=t+u*d^2*r ∧
      (radAlt112 d)^2∣r ∧ Nat.gcd L H∣t*d+4*u ∧
      t^2*u^3*r*(x*(x+2))^2 < 64*L^5 := by
  obtain ⟨g,d,n,H,L,Q,hg,hd,hdn,hH,hl,_,hcn,hcl,_,ex,ey,en,ev,eX,_,_,_,eg,_,_,hins,_⟩ :=
    supportAlt112 hx hxy hs hu hv hc he
  obtain ⟨k,hk,hk',_⟩ := slowThree112 hx hxy hs hslow
  have hn : 0<n := by omega
  have ekn : n*k=d^3*(4*g^2) := by
    apply Nat.mul_right_cancel hg
    rw [ex,ey] at hk'
    linarith only [hk']
  obtain ⟨r,er⟩ := (hcn.symm.pow_right 3).dvd_of_dvd_mul_left
    (show n∣d^3*(4*g^2) by rw [←ekn];exact dvd_mul_right _ _)
  have hr : 0<r := Nat.pos_of_mul_pos_left (a:=n) (by rw [←er];positivity)
  have ek : k=d^3*r := by
    apply Nat.mul_left_cancel hn
    rw [ekn,er];ring
  have ec : n*(4*L)+4*u=n*(u*d^2*r)+4*v := by
    linarith only [eg,congrArg (u*d^2 * ·) er]
  have ltL : u*d^2*r<4*L := by
    have rel : 4*L*H+4=n*d^2*r := by
      apply Nat.mul_left_cancel hu
      linarith only [ec,congrArg (4 * ·) ev,congrArg (4*L * ·) en]
    apply Nat.lt_of_mul_lt_mul_right (a:=H)
    linarith only [rel,ek,hk,congrArg (· * (d^2*r)) en]
  let t := 4*L-u*d^2*r
  have ht : 0<t := Nat.sub_pos_of_lt ltL
  have et : 4*L=t+u*d^2*r := (Nat.sub_add_cancel ltL.le).symm
  have evt : 4*v=n*t+4*u := by
    rw [et,mul_add] at ec
    omega
  have eu : 4*(v-u)=n*t := by rw [Nat.mul_sub,evt,Nat.add_sub_cancel]
  have erh : d^3*r=4+t*H := by
    apply Nat.mul_left_cancel hu
    linarith only [evt,congrArg (d * ·) et,congrArg (4 * ·) ev,congrArg (· * t) en]
  have hrad : radAlt112 d∣g := by
    refine dvd_trans (Finset.prod_dvd_prod_of_subset d.primeFactors g.primeFactors id ?_)
      (Nat.prod_primeFactors_dvd g)
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hp',hins p hp' (Or.inl (Nat.dvd_of_mem_primeFactors hp)),hg.ne'⟩
  have hrad2 : radAlt112 d^2∣r := by
    have co := (hcn.of_dvd_left (show radAlt112 d∣d from Nat.prod_primeFactors_dvd d)).pow_left 2
    apply co.dvd_of_dvd_mul_left
    rw [←er]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hrad 2) _
  refine ⟨d,n,g,L,H,r,t,hd,hdn,hg,hl,hH,hr,ht,hcn,hcl,ex,ey,ev,eX,en,er,eu,erh,et,hrad2,?_,?_⟩
  · have hh : t*d+4*u+t*u*H=4*d*L := by
      linarith only [evt,congrArg (4 * ·) ev,congrArg (· * t) en]
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right L H) (t*u))).mp
    rw [hh]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have h1 : t*u*H<4*d*L := by
    have hpos : 0<t*d := by positivity
    linarith only [hpos,hu,evt,congrArg (4 * ·) ev,congrArg (· * t) en]
  have h2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h1 (by decide : 2≠0))
    (show 0<u*r by positivity)
  have h3 := Nat.mul_lt_mul_of_pos_right ltL (show 0<16*L^2 by positivity)
  rw [eX]
  linarith only [Nat.mul_lt_mul_of_pos_right h2 (show 0<L^2 by positivity),
    Nat.mul_lt_mul_of_pos_right h3 (show 0<L^2 by positivity)]

private theorem dropPrimeSlow113 {x y u v i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ a : ℕ, a≤2 → same98 (x+a) (y+a)) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) (hi : i=0 ∨ i=2) (hm : ¬x+i∣y+i) :
    ∃ p : ℕ, drop106 x y i p ∧ p^2∣x+i ∧ p∣v ∧ p∣y-x := by
  obtain ⟨p,hp⟩ := down106 hx hxy hm
  obtain ⟨hpr,hpx,hlt⟩ := hp
  have hpy := (hs i (by omega) p hpr).mp hpx
  have hsq : p^2∣x+i := (hpr.pow_dvd_iff_le_factorization (by omega : x+i≠0)).mpr (by
    have := hpr.factorization_pos_of_dvd (by omega : y+i≠0) hpy
    omega)
  refine ⟨p,⟨hpr,hpx,hlt⟩,hsq,?_,by rw [show y-x=y+i-(x+i) by omega];exact Nat.dvd_sub hpy hpx⟩
  have hdiv : x+i∣v*(y+i) := by
    have hh : x+i∣block95 x := by
      unfold block95
      rcases hi with rfl|rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact dvd_mul_left _ _
    rw [show y+i=y-x+(x+i) by omega,mul_add,he]
    exact dvd_add (dvd_mul_of_dvd_right hh _) (dvd_mul_left _ _)
  have hl := (Nat.factorization_le_iff_dvd (show x+i≠0 by omega)
    (show v*(y+i)≠0 from Nat.mul_ne_zero hv.ne' (by omega))).mpr hdiv p
  rw [Nat.factorization_mul hv.ne' (by omega),Finsupp.add_apply] at hl
  exact Nat.dvd_of_factorization_pos (by omega)

theorem dropsSlow113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ a : ℕ, a≤2 → same98 (x+a) (y+a)) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) (hslow : y+1∣4*(x+1)^3) :
    ∃ p q : ℕ, p≠q ∧ drop106 x y 0 p ∧ drop106 x y 2 q ∧
      p^2∣x ∧ q^2∣x+2 ∧ p*q∣v ∧ p*q∣y-x := by
  have h0 := (endpointsSlow113 (i:=0) (j:=2) hx hxy hs hslow (by decide) (by decide)).1
  have h2 := (endpointsSlow113 (i:=2) (j:=0) hx hxy hs hslow (by decide) (by decide)).1
  obtain ⟨p,hp,hpx,hpv,hpd⟩ := dropPrimeSlow113 hx hxy hs hv he (Or.inl rfl) h0
  obtain ⟨q,hq,hqx,hqv,hqd⟩ := dropPrimeSlow113 hx hxy hs hv he (Or.inr rfl) h2
  have hpq : p≠q := by
    rintro rfl
    have h : p^2∣2 := by simpa using Nat.dvd_sub hqx hpx
    have hl := Nat.le_of_dvd (by decide : 0<2) h
    have hh := Nat.pow_le_pow_left hp.1.two_le 2
    omega
  have co := (Nat.coprime_primes hp.1 hq.1).mpr hpq
  exact ⟨p,q,hpq,hp,hq,hpx,hqx,co.mul_dvd_of_dvd_of_dvd hpv hqv,co.mul_dvd_of_dvd_of_dvd hpd hqd⟩

end Stage113
