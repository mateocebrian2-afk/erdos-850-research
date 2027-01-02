import GapDual113

/-! A single smooth representative must pass all Lucas tests at all
divisors of the chosen modulus. The modulus can mix both endpoints. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem congrDual113 {u v d t n m : ℕ} (ht : t ≡ n [MOD m]) (k : ℕ) :
    (m : ℤ) ∣ testDual113 u v d t k ↔ (m : ℤ) ∣ testDual113 u v d n k := by
  have ht' := Int.natCast_modEq_iff.mpr ht
  have he : testDual113 u v d t k ≡ testDual113 u v d n k [ZMOD m] := by
    unfold testDual113
    exact ((ht'.sub_right _).mul_left _).add_right _
  rw [←Int.modEq_zero_iff_dvd,←Int.modEq_zero_iff_dvd]
  exact ⟨he.symm.trans,he.trans⟩

theorem sixDual113 {x y d g : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hg : 0<g)
    (ex : x+1=d*g) (hin : ∀ p : ℕ, p.Prime → p∣d → p∣g) :
    6≤g := by
  obtain ⟨p,q,hp,hq,hne,hpx,hqx⟩ := twoPrimes98 hx hxy hs (i:=1) (by decide)
  rw [ex] at hpx hqx
  have hpg : p∣g := (hp.dvd_mul.mp hpx).elim (hin p hp) id
  have hqg : q∣g := (hq.dvd_mul.mp hqx).elim (hin q hq) id
  have hcp := (Nat.coprime_primes hp hq).mpr hne
  have hle := Nat.le_of_dvd hg (hcp.mul_dvd_of_dvd_of_dvd hpg hqg)
  have := hp.two_le
  have := hq.two_le
  rcases lt_or_gt_of_ne hne with h|h
  · exact (Nat.mul_le_mul hp.two_le (show 3≤q by omega)).trans hle
  exact (Nat.mul_le_mul (show 3≤p by omega) hq.two_le).trans hle

private theorem radDvdDual113 {m n : ℕ} (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → p∣m → p∣n) : radAlt112 m∣n := by
  refine dvd_trans (Finset.prod_dvd_prod_of_subset m.primeFactors n.primeFactors id ?_)
    (Nat.prod_primeFactors_dvd n)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨hp',h p hp' (Nat.dvd_of_mem_primeFactors hp),hn.ne'⟩

def baseDual113 (u d L : ℕ) := u*radAlt112 L*(d*radAlt112 d)^2

theorem mainDual113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ g d n H L Q : ℕ, 6≤g ∧ 0<d ∧ d<n ∧ 0<H ∧ 0<L ∧ L<Q ∧
      x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ v=d*L ∧ d.Coprime L ∧ x*(x+2)=L*H ∧
      y*(y+2)=Q*H ∧ d^2*Q=L*n^2+u*(n+d) ∧
      (∀ p : ℕ, p.Prime → p∣Q → p∣H ∧ p∣2*u+v) ∧
      u*g^2*Nat.gcd Q (L*H^2)<(2*v+u)*Q ∧
      (2*v≤35*u ∨ 2*v+u≤u*g^2 →
        ∃ p : ℕ, p.Prime ∧ L.factorization p+2*H.factorization p<Q.factorization p) ∧
      ∀ M : ℕ, M∣Q → ∃ t : ℕ, 0<t ∧ t∣(u-v+(v-u))^(M*baseDual113 u d L).totient ∧
        t ≡ n [MOD M] ∧ t ≡ d [MOD u*radAlt112 L] ∧ L*t+u ≡ v [MOD (d*radAlt112 d)^2] ∧
        M∣L*t^2+u*(t+d) ∧ ∀ m : ℕ, m∣M → ∀ k : ℕ,
          ((m : ℤ) ∣ testDual113 u v d t k ↔ m∣L^k*H^(k+1)) ∧
          (¬3∣m → ((m : ℤ) ∣ testDual113 u v d t k ↔ m∣L^k*(2*u+v)^(k+1))) := by
  obtain ⟨g,d,n,H,L,Q,hg,hd,hdn,hH,hl,hQ,hcn0,hcl,hHg,ex,ey,en,ev,eX,eY,eQ,eF,
    eg,eq,_,hins,houts,hn,hout⟩ := supportAlt112 hx hxy hs hu hv hc he
  have h6 := sixDual113 hx hxy hs hg ex (fun p hp h => hins p hp (Or.inl h))
  have ho : ∀ p : ℕ, p.Prime → p∣Q → p∣H := fun p hp h => houts p hp (Or.inr h)
  refine ⟨g,d,n,H,L,Q,h6,hd,hdn,hH,hl,hQ,ex,ey,en,ev,hcl,eX,eY,eF,
    fun p hp h => ⟨ho p hp h,hout p hp h⟩,gapDual113 hu hv hd hl ev en eQ eF,?_,?_⟩
  · intro h
    apply deepDual113 hu hv hd hl hH ev en eQ eF
    rcases h with h|h
    · have h36 := Nat.mul_le_mul_left u (Nat.pow_le_pow_left h6 2)
      norm_num at h36
      omega
    exact h
  intro M hM
  have hD : 0<u-v+(v-u) := by have := (cube111 hx hxy hs hu hv he).1;omega
  have hcn : n.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpm
    exact hp.not_dvd_one (by simpa only [hHg.gcd_eq_one] using Nat.dvd_gcd (ho p hp (hpm.trans hM)) (hins p hp (Or.inr hpn)))
  have hpos := Nat.pos_of_dvd_of_pos hM (show 0<Q by omega)
  have hradH : radAlt112 L∣H := radDvdDual113 hH (fun p hp h => houts p hp (Or.inl h))
  have hradg : radAlt112 d∣g := radDvdDual113 hg (fun p hp h => hins p hp (Or.inl h))
  have h1 : n ≡ d [MOD u*radAlt112 L] := by
    rw [en]
    simpa only [add_zero] using (mul_dvd_mul_left u hradH).modEq_zero_nat.add_left d
  have h2 : L*n+u ≡ v [MOD (d*radAlt112 d)^2] := by
    have hh : (d*radAlt112 d)^2 ∣ u*d^2*g^2 := by
      rw [mul_pow,mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hradg 2)) _
    rw [←eg]
    simpa only [zero_add] using hh.modEq_zero_nat.add_right v
  have hcu0 : n.Coprime (u*radAlt112 L) := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpu
    have hpd := (h1.dvd_iff hpu).mp hpn
    exact hp.not_dvd_one (by simpa only [hcn0.gcd_eq_one] using Nat.dvd_gcd hpd hpn)
  have hcd := hcn0.symm.mul_right (Nat.Coprime.of_dvd_right (Nat.prod_primeFactors_dvd d) hcn0.symm)
  have hcp : n.Coprime (M*baseDual113 u d L) :=
    hcn.mul_right (hcu0.mul_right (hcd.pow_right _))
  have hbp : 0<M*baseDual113 u d L := by
    have hrL := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd L) hl
    have hrd := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd d) hd
    unfold baseDual113 radAlt112
    positivity
  obtain ⟨t,ht,htD,htr⟩ := periodAlt112 hD hbp (by omega : 0<n) hcp hn
  have htn := htr.of_dvd (dvd_mul_right _ _)
  have htb := htr.of_dvd (dvd_mul_left _ _)
  unfold baseDual113 at htb
  refine ⟨t,ht,htD,htn,(htb.of_dvd (dvd_mul_right _ _)).trans h1,
    (((htb.of_dvd (dvd_mul_left _ _)).mul_left L).add_right u).trans h2,?_,?_⟩
  · apply ((((htn.pow 2).mul_left L).add ((htn.add_right d).mul_left u)).dvd_iff
      (dvd_refl M)).mpr
    rw [←eF]
    exact dvd_mul_of_dvd_right hM _
  intro m hm k
  have hmq := hm.trans hM
  have hcu : m.Coprime u := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpu
    have hpv := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpu 2)).mp (hout p hp (hpm.trans hmq))
    exact hp.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd hpu hpv)
  rw [congrDual113 (htn.of_dvd hm),exactDual113 ev eF en hmq hcu]
  exact ⟨Iff.rfl,fun h3 => transferDual113 hc ev en eg eq ho hout hmq h3 k⟩

end Stage113
