import GeneralCollision74
import HigherGap71
namespace Stage74
open Stage70 Stage71
set_option maxHeartbeats 0

/-- Both residue signs now attain depth six for fourth and eighth roots,
    with the clearing scale reinstated by the 2-adic carry. -/
theorem highNormalizedOne74 (p q a c d t u Z s : Nat) (eps : Int) (hp : p.Prime)
    (hpmin : 970000000000000<p) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (ha : 5≤a) (hca : c<a) (hheight : 2^a≤p) (hd : 36≤d)
    (hZ : 0<Z) (hZodd : Odd Z) (hT : 3^(t-u)=Z^(2^s)) (hs : s=2∨s=3)
    (heps : eps=1∨eps=-1) (hres : (Z:ZMod p)=(eps:ZMod p))
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^((2^s)*36)<3^(t-u) := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := p^6
  let U := 2^a
  let m := 2^s
  let S := highTail71 m u 6 ((P:Int)*(U:Int))
  have hm : m=4∨m=8 := by unfold m; rcases hs with rfl|rfl <;> decide
  have H := shifted70 p q a 6 c d t u htu hx hy
  rw [hT] at H
  change Z^m*(1+P*U)^u=1+2^c*p^d at H
  have hdiv : ((P:Nat):Int)^6∣(Z:Int)^m*(1+(P:Int)*(U:Int))^u-1 := by
    have H0 : P^6∣2^c*p^d := by
      unfold P
      rw [←pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hd) _
    have HH := Int.ofNat_dvd.mpr H0
    push_cast at HH
    have HE := congrArg Int.ofNat H
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at HE
    norm_num at HE
    have H1 : (Z:Int)^m*(1+(P:Int)*(U:Int))^u-1=(2:Int)^c*(p:Int)^d := by linarith only [HE]
    rw [H1]
    exact HH
  have hpow := highPowerCong71 (P:Int) (U:Int) (Z:Int) m u 6 hm hu (by decide) hdiv
  have hpow' : (p:Int)^36∣((highScale71:Int)*(Z:Int))^(2^s)-S^(2^s) := by
    simpa [S,P,m,←pow_mul] using hpow
  obtain ⟨hbs,hbs2⟩ := highBounds71 p 6 U m u 6 hpmin (by unfold U; positivity) hheight hm hu (by decide) (by decide) le_rfl
  change 0<(-1:Int)^(6-1)*S at hbs
  change 2*((-1:Int)^(6-1)*S)<(P:Int)^6 at hbs2
  unfold P at hbs2
  push_cast at hbs2
  rw [←pow_mul] at hbs2
  norm_num at hbs hbs2
  have Hpos : 0<(p:Int)^36 := by positivity
  have Hlo : -(((2-1:Nat):Int)*highScale71*(p:Int)^36)<S := by norm_num [highScale71]; linarith only [hbs2,Hpos]
  have Hhi : S<((2-1:Nat):Int)*highScale71*(p:Int)^36 := by norm_num [highScale71]; linarith only [hbs,Hpos]
  have hPp : p∣P := by unfold P; exact dvd_pow_self p (by decide)
  have hxp : (p:Int)∣(P:Int)*(U:Int) := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hPp) _
  have hSdiv := hxp.trans (highConstMod71 m u 6 ((P:Int)*(U:Int)) hm hu (by decide))
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hSdiv
  push_cast at hcast
  have hSmod : (S:ZMod p)=(highScale71:ZMod p) := sub_eq_zero.mp hcast
  have hST := highTailTwo74 p a 6 s u 6 ha hs hu (by decide) (by decide)
  change ((highScale71*2^(a-s):Nat):Int)∣S-(highScale71:Int) at hST
  have h2S : ((2*highScale71:Nat):Int)∣S-(highScale71:Int) := by
    have H : 2∣(2:Nat)^(a-s) := dvd_pow_self _ (by omega)
    have H' := Nat.mul_dvd_mul_left highScale71 H
    rw [mul_comm highScale71 2] at H'
    exact (Int.natCast_dvd_natCast.mpr H').trans hST
  have hcarry := twoScaleDiv74 highScale71 Z eps S heps hZodd h2S
  have heps2 : eps^2=1 := by rcases heps with rfl|rfl <;> norm_num
  have hno := noCollisionGeneral74 p q a 6 c d t u Z highScale71 s eps S
    (hp.odd_of_ne_two (by omega)) (by decide) (by omega) (by omega) hca htu heps2 hT hST hx hy
  have H1 := normalizedRoot74 p 36 highScale71 Z 2 s eps S hp (by decide)
    (by decide) (by norm_num [highScale71]; omega) hZ (by omega) heps hres hSmod Hlo Hhi hno hcarry hpow'
  rw [Nat.mul_comm (2^s) 36,pow_mul,hT]
  exact Nat.pow_lt_pow_left H1 (by positivity)

/-- If a fourth or eighth root is ±1, normalized carry consumes
    at least 36 times its degree in the remaining exponent gap. -/
theorem highNormalizedSign74 (p q a c d t u s : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a)
    (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d)
    (hs : s=2∨s=3) (hdiv : 2^s∣t-u)
    (hres : ((3:ZMod p)^((t-u)/(2^s)))=1 ∨ ((3:ZMod p)^((t-u)/(2^s)))=-1)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (2^s)*36<d-6*u := by
  let Z := 3^((t-u)/(2^s))
  have hZ : 0<Z := by unfold Z; positivity
  have hZodd : Odd Z := (by decide : Odd (3:Nat)).pow
  have hT : 3^(t-u)=Z^(2^s) := by unfold Z; rw [←pow_mul,Nat.div_mul_cancel hdiv]
  have H : p^((2^s)*36)<3^(t-u) := by
    rcases hres with H|H
    · have Hr : (Z:ZMod p)=(1:Int) := by unfold Z; push_cast; exact H
      exact highNormalizedOne74 p q a c d t u Z s 1 hp hpmin htu.le hu ha hca hheight (by omega) hZ hZodd hT hs (Or.inl rfl) Hr hx hy
    · have Hr : (Z:ZMod p)=(-1:Int) := by unfold Z; push_cast; exact H
      exact highNormalizedOne74 p q a c d t u Z s (-1) hp hpmin htu.le hu ha hca hheight (by omega) hZ hZodd hT hs (Or.inr rfl) Hr hx hy
  have Hup := shiftUpper70 p q a 6 c d t u hp.pos hca (by have := hu.1; omega) htu.le (by omega) hx hy
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (H.trans Hup)

theorem fourthPrimitive74 (p q a c d t u : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a)
    (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d)
    (hgap : d-6*u≤144) (hdiv : 4∣t-u)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ((3:ZMod p)^((t-u)/4))^2 = -1 ∧ 4∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let z := (3:ZMod p)^((t-u)/4)
  have hz4 : z^4=1 := rootPowerEq71 p q a c d t u 4 hp htu.le (by omega) (by decide) hdiv hx hy
  have hz2 : (z^2)^2=1 := by rw [←pow_mul]; exact hz4
  have hroot : z^2=1∨z^2= -1 := by simpa using hz2
  have hn : z^2≠1 := by
    intro H
    have hr : z=1∨z=-1 := by simpa using H
    have hg := highNormalizedSign74 p q a c d t u 2 hp hpmin hheight ha hca htu hu hd (Or.inl rfl) hdiv hr hx hy
    omega
  have H2 : z^2=-1 := hroot.resolve_left hn
  have Ho4 : orderOf z∣4 := orderOf_dvd_of_pow_eq_one hz4
  have Ho2 : ¬orderOf z∣2 := fun H => hn (orderOf_dvd_iff_pow_eq_one.mp H)
  have Ho4' : orderOf z∣2^2 := by simpa using Ho4
  obtain ⟨k,hk,heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp Ho4'
  have hk2 : k=2 := by
    by_contra H
    have Hk : k≤1 := by omega
    rw [heq] at Ho2
    exact Ho2 (by simpa using pow_dvd_pow (2:Nat) Hk)
  have Hoe : orderOf z=4 := by simpa [hk2] using heq
  have hzn : z≠0 := by
    intro h; rw [h] at hz4; norm_num at hz4
  have H := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hzn)
  rw [Hoe] at H
  exact ⟨H2,H⟩


#print axioms Stage74.highNormalizedSign74
#print axioms Stage74.fourthPrimitive74
end Stage74
