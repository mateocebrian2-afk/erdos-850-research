import Grid85

namespace Stage86
open Real Stage85
set_option maxHeartbeats 1700000
variable {p d M E T h K I V W : ℕ}

/-- The actual grid sizes, enough for injectivity, the line argument
    and the binomial coefficient bound on every translate. -/
structure Params86 (p d M E T h K I V W : ℕ) : Prop where
  hmin : 46≤h
  imin : 600*h<I
  kmin : 0<K
  kmax : K<p
  kmul : K≤300*h*I
  iupper : 300000*h*I ≤ 1001*K
  mmax : M<p
  card : K^2<I^2*V
  big : 2*M*I^2+1000*h*(E+T)<p
  xy : ∀ (r s v : ℕ), r<2*I → s<2*I → v<2*W*V → 4*(M*r+E*v+(M*s+T*v))<d*K
  dk : d*K<p
  hx : ∀ (r : Fin I) (v : Fin V), M*r.val+E*v.val<p
  hy : ∀ (s : Fin I) (v : Fin V), M*s.val+T*v.val<p

/-- Enough room to lift all required finite field equalities. -/
theorem room86 (H : Narrow85 p d M E T) : (d:ℝ)*(log p)^30 < p := by
  let P := log p
  have hp : 30000000<P := H.hpL
  have hP : 0<P := by linarith
  have hs := Real.sq_sqrt hP.le
  have hr : 1000<√P := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0<√P)
  rw [Real.log_sqrt hP.le] at hl
  have hlp : 30 * log P < 0.17*P := by
    nlinarith only [hl,hs,mul_pos (sub_pos.mpr hr) (Real.sqrt_pos.mpr hP)]
  have hd : 0 < (d:ℝ) := by exact_mod_cast H.hd
  have hpp : 0 < (p:ℝ) := by exact_mod_cast H.hp.pos
  change (d:ℝ)*P^30 < p
  apply (Real.log_lt_log_iff (by positivity) hpp).mp
  rw [Real.log_mul hd.ne' (by positivity),Real.log_pow]
  push_cast
  change log d + 30*log P < P
  linarith only [hlp,show log d < 0.83*P from H.upper]

theorem exponents86 (H : Narrow85 p d M E T) : (E:ℝ)+T<2*d*log p := by
  have hp : 0<log p := by linarith only [H.hpL]
  have h2 : (0.5:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have h3 := h2.trans (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ)≤3))
  have hm : (M:ℝ)≤d := by exact_mod_cast H.mhi
  linarith only [H.pos, mul_le_mul_of_nonneg_right hm hp.le,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) E),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) T)]

private theorem roomBig86 {P D H K I M U : ℝ} (hp : 30000000<P)
    (hd : 0<D) (hh : 0≤H) (hh' : H≤P) (hk : K≤P^8) (hi : 0≤I)
    (hi' : I≤K) (hm' : M≤D) (hu : U<2*D*P) :
    2*M*I^2+1000*H*U<D*P^30 := by
  have hp1 : 1≤P := by linarith
  have h1 : 2*M*I^2 ≤ 2*D*P^16 := by
    rw [show (16:ℕ)=8*2 by decide,pow_mul]
    gcongr
    exact hi'.trans hk
  have h2 : 1000*H*U ≤ 1000*P*(2*D*P) := by
    apply (mul_le_mul_of_nonneg_left hu.le (by positivity : 0≤1000*H)).trans
    gcongr
  have h3 : P^2 ≤ P^16 := pow_le_pow_right₀ hp1 (by decide)
  have h4 : 2002*P^16 < P^30 := by
    calc
      _ < P*P^16 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = P^17 := by ring
      _ ≤ _ := pow_le_pow_right₀ hp1 (by decide)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hd.le,
    mul_lt_mul_of_pos_left h4 hd]

private theorem gridSize86 (H : Narrow85 p d M E T)
    (hh : h=⌈log d⌉₊) (hk : K=⌈200000000*(h:ℝ)^5*log p⌉₊)
    (hi : I=⌈(K:ℝ)/(300*h)⌉₊) :
    46≤h ∧ (h:ℝ)≤log p ∧ 600*h<I ∧ 0<K ∧ (K:ℝ)≤(log p)^8 ∧
    K≤300*h*I ∧ 300000*h*I≤1001*K ∧ 100*I≤K := by
  let P := log p
  have hp : 30000000<P := H.hpL
  have hp1 : 1≤P := by linarith
  have hl := H.lower
  have hh46 : 46≤h := by
    have hu : log d ≤ h := by rw [hh]; exact Nat.le_ceil _
    by_contra! h46
    have h45 : (h:ℝ) ≤ 45 := by exact_mod_cast (show h≤45 by omega)
    linarith
  have hh1 : (1:ℝ)≤h := by exact_mod_cast (show 1≤h by omega)
  have hhP : (h:ℝ)≤P := by
    have ht : (h:ℝ) < log d+1 := by rw [hh]; exact Nat.ceil_lt_add_one (by linarith)
    linarith only [ht,hp,show log d<0.83*P from H.upper]
  have hK0 : 200000000*(h:ℝ)^5*P ≤ K := by rw [hk]; exact Nat.le_ceil _
  have hK' : (K:ℝ) < 200000000*(h:ℝ)^5*P+1 := by
    rw [hk]
    exact Nat.ceil_lt_add_one (by positivity)
  have hK : 300000*(h:ℝ)^2 < K := by
    have h1 : (h:ℝ)^2 ≤ h^5*P := by
      exact le_trans (pow_le_pow_right₀ hh1 (by decide : 2≤5))
        (le_mul_of_one_le_right (by positivity) hp1)
    linarith only [h1,hK0,one_le_pow₀ hh1 (n:=2)]
  have he : 300000*h^2<K := by exact_mod_cast hK
  have hK8 : (K:ℝ) ≤ P^8 := by
    have h1 : (h:ℝ)^5*P ≤ P^6 := by rw [show (6:ℕ)=5+1 by decide,pow_succ P 5];gcongr
    have h2 : (200000001:ℝ) ≤ P^2 := by nlinarith
    linarith only [hK',h1,one_le_pow₀ hp1 (n:=6),mul_le_mul_of_nonneg_right h2
      (show 0≤P^6 by positivity)]
  have hden : 0<300*(h:ℝ) := by linarith
  have hI0 : (K:ℝ)/(300*h) ≤ I := by rw [hi]; exact Nat.le_ceil _
  have hI' : (I:ℝ)<(K:ℝ)/(300*h)+1 := by rw [hi];exact Nat.ceil_lt_add_one (by positivity)
  have hI1 : K≤300*h*I := by
    rw [mul_comm]
    exact_mod_cast (div_le_iff₀ hden).mp hI0
  have hI2 : 300000*h*I ≤ 1001*K := by
    have h1 := (lt_div_iff₀ hden).mp (show (I:ℝ)-1<K/(300*(h:ℝ)) by linarith)
    have h2 : 300000*(h:ℝ)*I ≤ 1001*K := by
      linarith only [h1,hK,pow_le_pow_right₀ hh1 (by decide : 1≤2)]
    exact_mod_cast h2
  have hI3 : 600*h<I := by
    by_contra! he'
    have h1 := Nat.mul_le_mul_left (300*h) he'
    nlinarith only [he,h1,hI1]
  have hI4 : 100*I≤K := by
    have h1 := Nat.mul_le_mul_right I (show 300000≤300000*h by omega)
    omega
  exact ⟨hh46,hhP,hI3,by omega,hK8,hI1,hI2,hI4⟩

private theorem gridHeight86 (H : Narrow85 p d M E T)
    (hh46 : 46≤h) (hk : K=⌈200000000*(h:ℝ)^5*log p⌉₊)
    (hi : 100*I≤K) (hv : V=100000*h^2) (hw : W=4*h^2)
    (r s v : ℕ) (hr : r<2*I) (hs : s<2*I) (hu : v<2*W*V) :
    4*(M*r+E*v+(M*s+T*v))<d*K := by
  have hp : 0<log p := by linarith only [H.hpL]
  have hd : 0 < (d:ℝ) := by exact_mod_cast H.hd
  have hh1 : (1:ℝ)≤h := by exact_mod_cast (show 1≤h by omega)
  have hK0 : 200000000*(h:ℝ)^5*log p ≤ K := by rw [hk]; exact Nat.le_ceil _
  have hcost : 200*W*V*(E+T) < d*K := by
    rw [hv,hw]
    have hu := mul_lt_mul_of_pos_left (exponents86 H)
      (show 0<200*(4*(h:ℝ)^2)*(100000*(h:ℝ)^2) by positivity)
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh1 (by decide : 4≤5))
      (show 0 ≤ d*log p by positivity)
    have h2 : (200:ℝ)*(4*(h:ℝ)^2)*(100000*(h:ℝ)^2)*(E+T)<d*(K:ℝ) := by
      linarith only [hu,h1,mul_le_mul_of_nonneg_left hK0 hd.le,
        show 0≤(h:ℝ)^4*d*log p by positivity]
    exact_mod_cast h2
  have hsr : 25*(r+s) ≤ K := by omega
  have h1 : M*(r+s) ≤ d*(r+s) := Nat.mul_le_mul_right _ H.mhi
  have h2 : (E+T)*v ≤ (E+T)*(2*W*V) := Nat.mul_le_mul_left _ hu.le
  nlinarith only [h1,h2,hcost,Nat.mul_le_mul_left d hsr, Nat.zero_le (d*K)]

theorem params86 (H : Narrow85 p d M E T)
    (hh : h=⌈log d⌉₊) (hk : K=⌈200000000*(h:ℝ)^5*log p⌉₊)
    (hi : I=⌈(K:ℝ)/(300*h)⌉₊) (hv : V=100000*h^2) (hw : W=4*h^2) :
    Params86 p d M E T h K I V W := by
  obtain ⟨hh46,hhP,hi0,hk0,hk8,hkm,hup,hik⟩ := gridSize86 H hh hk hi
  have hd : 0 < (d:ℝ) := by exact_mod_cast H.hd
  have hdk : d*K<p := by
    have hk30 := hk8.trans (pow_le_pow_right₀
      (show 1 ≤ log p by linarith only [H.hpL]) (by decide : 8≤30))
    exact_mod_cast (mul_le_mul_of_nonneg_left hk30 hd.le).trans_lt (room86 H)
  have hkmax : K<p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ H.hd) hdk
  have hmmax : M<p := (H.mhi.trans (Nat.le_mul_of_pos_right _ hk0)).trans_lt hdk
  have hcard : K^2<I^2*V := by
    rw [hv]
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hkm 2)
    have h1 : 0 < h^2*I^2 := by
      have : 0<I := by omega
      positivity
    nlinarith only [h1]
  have hbig : 2*M*I^2+1000*h*(E+T)<p := by
    have hm : (M:ℝ) ≤ d := by exact_mod_cast H.mhi
    have hik' : (I:ℝ) ≤ K := by exact_mod_cast (show I≤K by omega)
    have hl := roomBig86 H.hpL hd (by positivity) hhP hk8
      (by positivity) hik' hm (exponents86 H)
    exact_mod_cast hl.trans (room86 H)
  have hxy := gridHeight86 H hh46 hk hik hv hw
  have hw1 : 0<W := by rw [hw]; positivity
  have hi1 : 0<I := by omega
  have hv1 : V≤2*W*V := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨hh46,hi0,hk0,hkmax,hkm,hup,hmmax,hcard,hbig,hxy,hdk,?_,?_⟩
  · intro r v
    have h0 := hxy r 0 v (by omega) (by omega) (by omega)
    omega
  · intro s v
    have h0 := hxy 0 s v (by omega) (by omega) (by omega)
    omega

end Stage86
#print axioms Stage86.room86
#print axioms Stage86.exponents86
#print axioms Stage86.params86
