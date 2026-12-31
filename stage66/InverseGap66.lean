import BinomialTail66
import DetValuations65
namespace Stage66
open Stage65
set_option maxHeartbeats 0

/-- A single coefficient estimate from the large p and left equation
    supplies all the digits of a truncated binomial. -/
theorem digitsFit66 (p q b D k : Nat) (hp : 1<p) (hD : 1≤D) (hDp : D<p)
    (hk : k-1≤b) (hq : p^b<q) :
    (∀ j<k, D.choose j<3*q) ∧ 2*D.choose (k-1)<3*q := by
  have H (j : Nat) (hj : j≤k-1) : D.choose j<q := by
    refine (Nat.choose_le_pow D j).trans_lt ?_
    have h1 := Nat.pow_le_pow_left hDp.le j
    have h2 := Nat.pow_le_pow_right (by omega : 0<p) (hj.trans hk)
    exact (h1.trans h2).trans_lt hq
  refine ⟨fun j hj => (H j (by omega)).trans_le (by omega),?_⟩
  have HH := H (k-1) (by omega)
  omega

/-- The determinant divisibilities jointly give m^k|Delta for m=3q
    when k≤u. Use both exact valuations from stage 65. -/
theorem actualJointDvd66 (p q a b c d t u B D J k : Nat)
    (hp : 5≤p) (hq : q.Prime) (hq11 : 11≤q)
    (hB : 0<B) (hBe : 2∣B) (hBq : B<q) (hc : 3≤c)
    (ht : 0<t) (hu : 0<u) (hk : k≤u) (hkt : k≤t)
    (hJ : J+c*B=a*D) (hrel : d*B=b*D)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ((3*q:Nat):Int)^k∣(((3*q:Nat):Int)-1)^D-(2:Int)^J := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hY : 1<2^c*p^d := by
    have H : 1<2^c := Nat.one_lt_pow (by omega : c≠0) (by decide)
    exact H.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have hDelta := (deltaIdentity65 (2^a*p^b) (2^c*p^d) B D J hY hB
      (mixed65 p a b c d B D J hJ hrel)).1
  obtain ⟨Hq,H3⟩ := originalVals65 p q a b c d t u B D J hp hq hq11 hB hBe hBq hc ht hu hJ hrel hy
  have hdq : q^k∣(2^a*p^b)^D-2^J := (padicValNat_dvd_iff_le hDelta.ne').mpr (by omega)
  have hd3 : 3^k∣(2^a*p^b)^D-2^J := (padicValNat_dvd_iff_le hDelta.ne').mpr (by omega)
  have hq3 : q.Coprime 3 := hq.coprime_iff_not_dvd.mpr (fun H => by
    have := Nat.le_of_dvd (by decide : 0<3) H; omega)
  have hd : (3*q)^k∣(2^a*p^b)^D-2^J := by
    rw [mul_pow]
    exact (hq3.symm.pow k k).mul_dvd_of_dvd_of_dvd hd3 hdq
  have hX : 2^a*p^b=3*q-1 := by omega
  rw [hX] at hd
  have H := Int.ofNat_dvd.mpr hd
  have hpositive : 2^J≤(3*q-1)^D := by rw [←hX]; exact le_of_lt (Nat.sub_pos_iff_lt.mp hDelta)
  push_cast [Nat.cast_sub hpositive,Nat.cast_sub (by omega : 1≤3*q)] at H
  exact H

theorem actualLower66 (p q a b c d t u B D J k : Nat)
    (hp : 5≤p) (hq : q.Prime) (hq11 : 11≤q)
    (hB : 0<B) (hBe : 2∣B) (hBq : B<q) (hc : 3≤c)
    (ht : 0<t) (hu : 0<u) (hk : k≤u) (hkt : k≤t)
    (hD : Odd D) (hDp : D<p) (hko : Odd k) (hkD : k≤D+1) (hkb : k-1≤b)
    (hpq : p^b<q) (hJ : J+c*B=a*D) (hrel : d*B=b*D)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (3*q)^k<2*2^J := by
  obtain ⟨hcoeff,hlast⟩ := digitsFit66 p q b D k (by omega) (by have := hD.pos;omega) hDp hkb hpq
  exact jointBinomialLower66 (3*q) D k J (by omega) hD hko hkD hcoeff hlast
    (actualJointDvd66 p q a b c d t u B D J k hp hq hq11 hB hBe hBq hc ht hu hk hkt hJ hrel hx hy)

/-- If 2^a<=p^r, the joint residue lower bound forces a sharp lower
    bound on the reduced exponent D. All calculations are integral. -/
theorem heightRestriction66 (p q a b c B D J k r : Nat)
    (hp : 1<p) (hq : 0<q) (hk : 0<k) (hkD : k≤D)
    (hcB : 0<c*B) (hheight : 2^a≤p^r)
    (hJ : J+c*B=a*D) (hx : 2^a*p^b+1=3*q)
    (hL : (3*q)^k<2*2^J) :
    b*k<r*(D-k) := by
  by_contra! h
  have h2J : 2*2^J≤2^(a*D) := by
    rw [mul_comm 2,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have H1 : (2^a)^(D-k)≤p^(b*k) := by
    calc
      _ ≤ (p^r)^(D-k) := Nat.pow_le_pow_left hheight _
      _ = p^(r*(D-k)) := (pow_mul p r (D-k)).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) h
  have H2 : 2^(a*D)≤(2^a*p^b)^k := by
    calc
      _ = (2^a)^D := pow_mul 2 a D
      _ = (2^a)^k*(2^a)^(D-k) := by conv_lhs => rw [show D=k+(D-k) by omega,pow_add]
      _ ≤ (2^a)^k*p^(b*k) := Nat.mul_le_mul_left _ H1
      _ = _ := by rw [mul_pow,pow_mul p b k]
  have H3 : (2^a*p^b)^k<(3*q)^k := Nat.pow_lt_pow_left (by omega) hk.ne'
  exact (not_lt_of_ge ((h2J.trans H2).trans H3.le)) hL

theorem smallTernHeight66 (p q a b c d t u r : Nat)
    (hp : 1<p) (hheight : 2^a≤p^r) (hsmall : 3^t<p^1000)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    d<1000+u*(b+r) := by
  have hX : q≤p^(b+r) := by
    have H := Nat.mul_le_mul_right (p^b) hheight
    rw [←pow_add,Nat.add_comm r b] at H
    exact (show q≤2^a*p^b by omega).trans H
  have hY : p^d≤2^c*p^d := Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 2^c*p^d<3^t*q^u := by omega
  have HH : 3^t*q^u<p^1000*p^((b+r)*u) := by
    have hqpow := Nat.pow_le_pow_left hX u
    rw [←pow_mul] at hqpow
    exact Nat.mul_lt_mul_of_lt_of_le hsmall hqpow (by positivity)
  rw [←pow_add,Nat.mul_comm (b+r) u] at HH
  exact (Nat.pow_lt_pow_iff_right hp).mp (hY.trans_lt (h3.trans HH))

theorem largeTernHeight66 (p q a b c d t u r : Nat)
    (hp : 1<p) (hq : 0<q) (hheight : 2^a≤p^r)
    (hlarge : 3^(33*t)<q^u)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    33*d<34*u*(b+r) := by
  have hX : q≤p^(b+r) := by
    have H := Nat.mul_le_mul_right (p^b) hheight
    rw [←pow_add,Nat.add_comm r b] at H
    exact (show q≤2^a*p^b by omega).trans H
  have hY : p^d<3^t*q^u := by
    have h : p^d≤2^c*p^d := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have H := Nat.pow_lt_pow_left hY (by decide : 33≠0)
  rw [mul_pow,←pow_mul (3:Nat) t 33,←pow_mul q u 33,Nat.mul_comm t 33] at H
  have H1 := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hq (u*33))
  rw [←pow_add,show u+u*33=34*u by omega] at H1
  have H2 := Nat.pow_le_pow_left hX (34*u)
  rw [←pow_mul,Nat.mul_comm (b+r) (34*u)] at H2
  rw [←pow_mul p d 33,Nat.mul_comm d 33] at H
  exact (Nat.pow_lt_pow_iff_right hp).mp ((H.trans H1).trans_le H2)

/-- New family exclusion: combine the q-digit lower bound and the
    ternary height dichotomy without any logarithmic estimates. -/
theorem gRestriction66 (p q a b c d t u B D J g r : Nat)
    (hp : 1<p) (hq : 0<q) (hu : 0<u) (hr : 0<r)
    (hcB : 0<c*B) (hg : 0<g) (hd : d=g*D) (huD : u≤D)
    (hheight : 2^a≤p^r) (hJ : J+c*B=a*D)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hL : (3*q)^u<2*2^J)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) :
    (g*(u*(b+r))<1000*r+r*(u*(b+r))) ∨ 33*g<34*r := by
  have H := heightRestriction66 p q a b c B D J u r hp hq hu huD hcB hheight hJ hx hL
  have HD : u*(b+r)<r*D := by
    have h := Nat.mul_sub_left_distrib r D u
    rw [h] at H
    rw [mul_add,mul_comm u b,mul_comm u r]
    omega
  have HG := Nat.mul_lt_mul_of_pos_left HD hg
  have hgd : g*(r*D)=r*d := by rw [hd];ring
  rw [hgd] at HG
  rcases htern with hsmall|hlarge
  · left
    have H := Nat.mul_lt_mul_of_pos_left (smallTernHeight66 p q a b c d t u r hp hheight hsmall hx hy) hr
    rw [mul_add,mul_comm r 1000] at H
    exact HG.trans H
  · right
    have H := Nat.mul_lt_mul_of_pos_left (largeTernHeight66 p q a b c d t u r hp hq hheight hlarge hx hy) hr
    have H1 := Nat.mul_lt_mul_of_pos_left HG (by decide : 0<33)
    have H2 : (33*g)*(u*(b+r))<(34*r)*(u*(b+r)) := by
      calc
        _ = 33*(g*(u*(b+r))) := by ring
        _ < 33*(r*d) := H1
        _ = r*(33*d) := by ring
        _ < r*(34*u*(b+r)) := H
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right H2

#print axioms Stage66.actualLower66
#print axioms Stage66.heightRestriction66
#print axioms Stage66.gRestriction66
end Stage66
