import SquareRoot70
namespace Stage70
set_option maxHeartbeats 0

theorem shifted70 (p q a b c d t u : Nat) (htu : u≤t)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    3^(t-u)*(1+p^b*2^a)^u=1+2^c*p^d := by
  rw [show 1+p^b*2^a=2^a*p^b+1 by ring,hx,mul_pow,←mul_assoc,←pow_add,
    Nat.sub_add_cancel htu,←hy,add_comm]

theorem shiftUpper70 (p q a b c d t u : Nat) (hp : 0<p) (hca : c<a)
    (hu : 0<u) (htu : u≤t) (hbd : b*u≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    3^(t-u)<p^(d-b*u) := by
  by_contra! h
  have H := shifted70 p q a b c d t u htu hx hy
  have hX : (p^b*2^a)^u<(1+p^b*2^a)^u := Nat.pow_lt_pow_left (by omega) hu.ne'
  have H1 : p^(d-b*u)*(p^b*2^a)^u<3^(t-u)*(1+p^b*2^a)^u := by
    exact Nat.mul_lt_mul_of_le_of_lt h hX (by positivity)
  rw [H,mul_pow,←pow_mul p b u,←mul_assoc,←pow_add,Nat.sub_add_cancel hbd,←pow_mul 2 a u,mul_comm (p^d)] at H1
  have hca' : c+1≤a*u := by
    have HH := Nat.le_mul_of_pos_right a hu
    omega
  have h2 : 2^(c+1)≤2^(a*u) := Nat.pow_le_pow_right (by decide) hca'
  have h2' := Nat.mul_le_mul_right (p^d) h2
  rw [pow_succ] at h2'
  have hpos : 0<2^c*p^d := by positivity
  nlinarith only [H1,h2',hpos]


theorem rootObstruction70 (p q a b c d t u Z k : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (hca : c<a) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hZ : 0<Z) (hT : 3^(t-u)=Z^2)
    (hres : (Z:ZMod p)=(-1:ZMod p)^k)
    (hk : 0<k) (hk10 : k≤10) (hkb : k≤b) (hkd : k*b≤d) (hbd : b*u≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    2*(b*k-1)<d-b*u := by
  let P := p^b
  let U := 2^a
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
  have H1 := signedRootLower70 p b U Z u k hp hpmin (by unfold U; positivity) hheight hZ hu hk hk10 hkb hres hdiv
  have H2 : p^(2*(b*k-1))<3^(t-u) := by
    rw [Nat.mul_comm 2 (b*k-1),pow_mul,hT]
    exact Nat.pow_lt_pow_left H1 (by decide)
  have H3 := shiftUpper70 p q a b c d t u hp.pos hca (by have := hu.1; omega) htu hbd hx hy
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (H2.trans H3)

/-- The square-root argument tests both local signs. This theorem uses
    actual equations, without an assumed order or Wieferich valuation. -/
theorem squareGap70 (p q a b c d t u kE kO : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (hca : c<a) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (hb : 0<b) (hd : 0<d)
    (he : Even kE) (ho : Odd kO) (he0 : 0<kE) (ho0 : 0<kO)
    (he10 : kE≤10) (ho10 : kO≤10) (heb : kE≤b) (hob : kO≤b)
    (hed : kE*b≤d) (hod : kO*b≤d) (hbd : b*u≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    2*(b*kE-1)<d-b*u ∨ 2*(b*kO-1)<d-b*u := by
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
  · have hres : (Z:ZMod p)=(-1:ZMod p)^kE := by
      rw [he.neg_pow,one_pow]
      exact Hpos
    exact Or.inl (rootObstruction70 p q a b c d t u Z kE hp hpmin hheight hca htu hu hZ hT hres he0 he10 heb hed hbd hx hy)
  · have hres : (Z:ZMod p)=(-1:ZMod p)^kO := by
      rw [ho.neg_pow,one_pow]
      exact Hneg
    exact Or.inr (rootObstruction70 p q a b c d t u Z kO hp hpmin hheight hca htu hu hZ hT hres ho0 ho10 hob hod hbd hx hy)

/-- Direct strengthening of stage 68's low-height inverse frontier.
    Its explicit degree cap is used as a premise, independently of
    the stage-69 determinant sieve. -/
theorem excludeTwelve70 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (hca : c<a) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (hb : b=6∨b=12) (hl : b*b+b*u≤d) (hh : d<195+u*(b+1))
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    b=6 ∧ 6*u+59≤d := by
  rcases hb with rfl|rfl
  · have H := squareGap70 p q a 6 c d t u 6 5 hp hpmin hheight hca htu hu hTo (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) hx hy
    constructor
    · rfl
    · norm_num at H hl
      omega
  · have H := squareGap70 p q a 12 c d t u 10 9 hp hpmin hheight hca htu hu hTo (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) hx hy
    have hu15 := hu.2.1
    norm_num at H hh
    omega

#print axioms Stage70.rootObstruction70
#print axioms Stage70.squareGap70
#print axioms Stage70.excludeTwelve70
end Stage70

