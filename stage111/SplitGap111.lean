import SquareGap111

/-! Coprime endpoint exponents split the congruence on the compressed product
into two congruences, one on each of its two nontrivial factors. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2600000


theorem splitGap111 {A C X U V M a u c v : ℕ} (hu : 1<U) (hv : 1<V) (hM : M=U*V)
    (hac : Nat.Coprime a c) (huA : U^a=A^u) (hvC : V^c=C^v)
    (ha : 1 ≡ A [MOD X]) (hc : 1 ≡ C [MOD X]) :
    X.gcd (M-1)∣U-1 ∧ X.gcd (M-1)∣V-1 := by
  let G := X.gcd (M-1)
  have hgX : G∣X := Nat.gcd_dvd_left _ _
  have hgm : 1 ≡ U*V [MOD G] := by
    rw [←hM]
    exact (Nat.modEq_iff_dvd' (show 1≤M by nlinarith only [hu,hv,hM])).mpr
      (Nat.gcd_dvd_right _ _)
  have hua : 1 ≡ U^a [MOD G] := by
    rw [huA]
    simpa only [one_pow] using (ha.of_dvd hgX).pow u
  have hvc : 1 ≡ V^c [MOD G] := by
    rw [hvC]
    simpa only [one_pow] using (hc.of_dvd hgX).pow v
  have huc : 1 ≡ U^c [MOD G] := by
    have hh := hgm.pow c
    rw [one_pow,mul_pow] at hh
    exact hh.trans (by simpa only [mul_one] using hvc.symm.mul_left (U^c))
  have hd : G∣U-1 := by
    have h := Nat.dvd_gcd ((Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<U))).mp hua)
      ((Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<U))).mp huc)
    rwa [Nat.pow_sub_one_gcd_pow_sub_one,hac.gcd_eq_one,pow_one] at h
  have hU := (Nat.modEq_iff_dvd' hu.le).mpr hd
  refine ⟨hd,(Nat.modEq_iff_dvd' hv.le).mp (hgm.trans ?_)⟩
  simpa only [one_mul] using hU.symm.mul_right V

private theorem factorGap111 {G U V : ℕ} (hg : 0<G) (hu : 1<U) (hv : 1<V)
    (hdu : G∣U-1) (hdv : G∣V-1) (hne : U≠V) : 2*G^2+1<U*V := by
  obtain ⟨u,hu'⟩ := hdu
  obtain ⟨v,hv'⟩ := hdv
  have hu1 : 0<u := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hu';omega)
  have hv1 : 0<v := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hv';omega)
  have hne' : u≠v := by intro h;rw [h] at hu';omega
  have h1 := Nat.mul_le_mul_left G hu1
  have h2 := Nat.mul_le_mul_left G hv1
  rcases (show 2≤u ∨ 2≤v by omega) with h|h
  · have hu2 := Nat.mul_le_mul_left G h
    have hh := Nat.mul_le_mul (show 2*G+1≤U by omega) (show G+1≤V by omega)
    linarith only [hh,hg]
  have hv2 := Nat.mul_le_mul_left G h
  have hh := Nat.mul_le_mul (show G+1≤U by omega) (show 2*G+1≤V by omega)
  linarith only [hh,hg]

private theorem commonGap111 {A U m d : ℕ} (hu : 1<U) (hUA : U<A) (hd : 0<d)
    (he : A^m=U^d) :
    ∃ q a u : ℕ, 0<a ∧ A=q^a ∧ U^a=A^u := by
  have hm : 0<m := by
    by_contra! h
    rw [show m=0 by omega,pow_zero] at he
    have := Nat.one_lt_pow hd.ne' hu
    omega
  obtain ⟨q,u,a,_,hu',hua,hU',hA'⟩ := common109 (by omega : 0<U) hUA hd hm he.symm
  exact ⟨q,a,u,by omega,hA',by rw [hU',hA',←pow_mul,←pow_mul,mul_comm u]⟩

private theorem unitGap111 {A X t z : ℕ} (h : 2*A=2+t*X*z)
    (h2 : 2∣t*z) : 1 ≡ A [MOD X] := by
  obtain ⟨k,hk⟩ := h2
  rw [mul_right_comm t X z,hk] at h
  rw [show A=1+X*k by linarith only [h]]
  simpa only [add_zero] using (dvd_mul_right X k).zero_modEq_nat.add_left 1

theorem splitThree111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let G := (x+1).gcd (M-1)
    ∃ U V : ℕ, 1<U ∧ 1<V ∧ M=U*V ∧ G∣U-1 ∧ G∣V-1 ∧ 2*G^2+1<M := by
  let M := (t+1)/3
  obtain ⟨hm,hm3,h10,hz,hkX,_,_,_,hf,_⟩ := large108 hx hxy hs hd ht hred h3 h9 hn
  change t+1=3*M at hm
  change 10≤M at h10
  have hm1 : 1<M := by omega
  have htX : t≤2*(x+1) := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have htpos : 0<t := by omega
  have hx6 := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  obtain ⟨A,C,U,V,m,n,d,ha,hc,hu,hv,hdpos,hprod,hu',hv',hea,hec⟩ :=
    blocksThree109 hx hxy hs hd ht hred h3 hm hm3 hn
  have h2 : 2∣t ∨ 2∣x := by
    by_cases h : 2∣M
    · have := h.trans hz
      have hh : ¬2∣x → ¬2∣x*(x+2) := by
        intro h0 h'
        rcases Nat.prime_two.dvd_mul.mp h' with hh|hh <;> omega
      omega
    omega
  have hA := unitGap111 hea (h2.elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right (by omega) _))
  have hC := unitGap111 hec (h2.elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right h _))
  obtain ⟨A',C',_,_,hac,hAy,hCy,hA',hC',_⟩ :=
    rowsSymbol107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  have heA : A'=A := by omega
  have heC : C'=C := by omega
  subst A' C'
  have hUA : U<A := by
    have hh := Nat.mul_lt_mul_of_pos_left (show 2<(x+1)*(x+2) by nlinarith only [hx6]) htpos
    have hUM : U≤M := by rw [hprod];exact Nat.le_mul_of_pos_right _ (by omega)
    linarith only [hm,hea,hh,hUM,h10]
  have hVC : V<C := by
    have hh := Nat.mul_lt_mul_of_pos_left (show 2<(x+1)*x by nlinarith only [hx6]) htpos
    have hVM : V≤M := by rw [hprod];exact Nat.le_mul_of_pos_left _ (by omega)
    linarith only [hm,hec,hh,hVM,h10]
  obtain ⟨q,a,u,hap,hq,hau⟩ := commonGap111 hu hUA hdpos hu'
  obtain ⟨r,c,v,_,hr,hcv⟩ := commonGap111 hv hVC hdpos hv'
  rw [hq] at hea
  rw [hr] at hec
  have hco := coprimeGap111 hx6 (by omega : 8<t) htX hap hea hec
  obtain ⟨hdu,hdv⟩ := splitGap111 hu hv hprod hco hau hcv hA hC
  refine ⟨U,V,hu,hv,hprod,hdu,hdv,?_⟩
  have hne : U≠V := by
    intro he
    have hcop := hac.pow m n
    rw [hu',hv',←he] at hcop
    exact (Nat.one_lt_pow hdpos.ne' hu).ne ((Nat.coprime_self _).mp hcop).symm
  exact (factorGap111 (Nat.gcd_pos_of_pos_left _ (by omega : 0<x+1)) hu hv hdu hdv hne).trans_eq hprod.symm

end Stage111
