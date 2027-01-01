import AnySign73
namespace Stage73
open Stage70 Stage71
set_option maxHeartbeats 0
theorem squareBoundOne73 (p q a b c d t u Z k : Nat) (eps : Int) (hp : p.Prime)
    (hpmin : 970000000000000<p) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (ha : 5≤a) (hca : c<a) (hb : 0<b) (hZ : 0<Z) (hT : 3^(t-u)=Z^2)
    (heps : eps=1∨eps=-1) (hres : (Z:ZMod p)=(eps:ZMod p)) (hk : 0<k) (hk10 : k≤10)
    (hkd : k*b≤d)
    (digit : ∀ j<k, 2*(halfCoeff70 u j*(2^a)^j)<p^b)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^(2*(b*k))<(2*scale70)^2*3^(t-u) := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := p^b
  let U := 2^a
  let S := halfTail70 u k ((P:Int)*(U:Int))
  have H := shifted70 p q a b c d t u htu hx hy
  rw [hT] at H
  change Z^2*(1+P*U)^u=1+2^c*p^d at H
  have hdiv : ((P:Nat):Int)^k∣(Z:Int)^2*(1+(P:Int)*(U:Int))^u-1 := by
    have H0 : P^k∣2^c*p^d := by
      unfold P
      rw [←pow_mul,Nat.mul_comm b k]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hkd) _
    have HH := Int.ofNat_dvd.mpr H0
    push_cast at HH
    have HE := congrArg Int.ofNat H
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at HE
    norm_num at HE
    have H1 : (Z:Int)^2*(1+(P:Int)*(U:Int))^u-1=(2:Int)^c*(p:Int)^d := by linarith only [HE]
    rw [H1]
    exact HH
  have hpow := halfSquaredCong70 (P:Int) (U:Int) (Z:Int) u k hu hk10 hdiv
  have hpow' : (p:Int)^(b*k)∣((scale70:Int)*(Z:Int))^(2^1)-S^(2^1) := by
    simpa [S,P,pow_mul] using hpow
  obtain ⟨hbs,hbs2⟩ := halfBudget71 p b U u k hpmin (by unfold U; positivity) hu hk hk10 digit
  have hs2 : 2*((-1:Int)^(k-1)*S)<(p:Int)^(b*k) := by simpa [S,P,pow_mul] using hbs2
  have hPp : p∣P := by unfold P; exact dvd_pow_self p hb.ne'
  have hxp : (p:Int)∣(P:Int)*(U:Int) := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hPp) _
  have hSdiv := hxp.trans (halfConstMod70 u k ((P:Int)*(U:Int)) hu hk)
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hSdiv
  push_cast at hcast
  have hSmod : (S:ZMod p)=(scale70:ZMod p) := sub_eq_zero.mp hcast
  change 0<(-1:Int)^(k-1)*S at hbs
  have hsign2 : ((-1:Int)^(k-1))^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hsign : (-1:Int)^(k-1)=1∨(-1:Int)^(k-1)=-1 := by simpa using hsign2
  have hSlo : -(p:Int)^(b*k)<2*S := by rcases hsign with hs|hs <;> rw [hs] at hbs hs2 <;> linarith only [hbs,hs2]
  have hShi : 2*S<(p:Int)^(b*k) := by rcases hsign with hs|hs <;> rw [hs] at hbs hs2 <;> linarith only [hbs,hs2]
  have heps2 : eps^2=1 := by rcases heps with rfl|rfl <;> norm_num
  have hno := noCollision73 p q a b c d t u Z k eps hp (hp.odd_of_ne_two (by omega)) ha hca htu hu hk hk10 heps2 hT hx hy
  have H1 := nonzeroRootBound73 p (b*k) scale70 Z eps S hp (by decide)
    (show 2*scale70<p by unfold scale70; omega) hZ heps hres hSmod hSlo hShi hno (by simpa using hpow')
  rw [Nat.mul_comm 2 (b*k),pow_mul,hT,←mul_pow]
  exact Nat.pow_lt_pow_left H1 (by decide)

theorem squareBoth73 (p q a b c d t u k : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (ha : 5≤a) (hca : c<a) (hb : 0<b) (hd : 0<d)
    (hk : 0<k) (hk10 : k≤10) (hkd : k*b≤d)
    (digit : ∀ j<k, 2*(halfCoeff70 u j*(2^a)^j)<p^b)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^(2*(b*k))<(2*scale70)^2*3^(t-u) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hEven : Even (t-u) := by
    rcases hTo with ⟨m,hm⟩
    rcases hu.2.2 with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  obtain ⟨r,hr⟩ := hEven
  let Z := 3^r
  have hZ : 0<Z := by unfold Z; positivity
  have hT : 3^(t-u)=Z^2 := by rw [hr,←two_mul,Nat.mul_comm 2 r,pow_mul]
  have H := shifted70 p q a b c d t u htu hx hy
  rw [hT] at H
  have HC := congrArg (fun n : Nat => (n:ZMod p)) H
  push_cast at HC
  have hP : (p:ZMod p)^b=0 := by simp [hb.ne']
  have hD : (p:ZMod p)^d=0 := by simp [hd.ne']
  rw [hP,hD] at HC
  simp at HC
  rcases HC with Hpos|Hneg
  · exact squareBoundOne73 p q a b c d t u Z k 1 hp hpmin htu hu ha hca hb hZ hT (Or.inl rfl) (by exact_mod_cast Hpos) hk hk10 hkd digit hx hy
  · exact squareBoundOne73 p q a b c d t u Z k (-1) hp hpmin htu hu ha hca hb hZ hT (Or.inr rfl) (by simpa using Hneg) hk hk10 hkd digit hx hy

#print axioms Stage73.squareBoth73
end Stage73
