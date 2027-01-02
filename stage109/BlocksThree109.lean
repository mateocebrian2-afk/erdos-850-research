import Large108
import Mathlib.NumberTheory.Multiplicity

/-! Feed the two endpoint blocks to the lifting argument from a genuine
match. There is no bound on the central or endpoint multiplicities. -/
namespace Stage109
open Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 2600000

private theorem supportedThree109 {A M x t : ℕ} (ht : t+1=3*M)
    (hx : ¬3∣x) (hs : ∀ p : ℕ, p.Prime → p∣A → p∣x ∧ p∣t+1) :
    ∀ p : ℕ, p.Prime → p∣A → p∣x ∧ p∣M := by
  intro p hp hpa
  obtain ⟨hpx,hpe⟩ := hs p hp hpa
  rw [ht] at hpe
  refine ⟨hpx,(hp.dvd_mul.mp hpe).resolve_left ?_⟩
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
  exact hx (this ▸ hpx)

theorem blocksThree109 {x y t J K M : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (hm : t+1=3*M) (hm3 : M%3=1)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ A C U V m n d : ℕ, 1<A ∧ 1<C ∧ 1<U ∧ 1<V ∧ 0<d ∧ M=U*V ∧
      A^m=U^d ∧ C^n=V^d ∧ 2*A=2+t*(x+1)*(x+2) ∧ 2*C=2+t*(x+1)*x := by
  have hmon := (denominator106 hx hxy).mp hd
  obtain ⟨hj,hjt,hkj,p,hp,hpk,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 1<K := hp.one_lt.trans_le (Nat.le_of_dvd
    (by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega : 0<K) hpk)
  obtain ⟨A,C,ha,hc,hac,hA,hC,hea,hec,hsa,hsc⟩ := rowsSymbol107 hx hxy hs hmon ht
  obtain ⟨B,hb,hB,heb,hsb⟩ := central107 hx hxy hs hmon ht
  have ha' : y/x=A := by rw [hA,Nat.mul_div_cancel_left _ hx]
  have hc' : (y+2)/(x+2)=C := by rw [hC,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  have hb' : (y+1)/(x+1)=B := by rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  rw [ha',hc',hb'] at hn
  have hsA := supportedThree109 hm (by omega : ¬3∣x) hsa
  have hsC := supportedThree109 hm (by omega : ¬3∣x+2) hsc
  have hk3 : 3∣K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hmk : M.Coprime K := by
    apply Nat.coprime_of_dvd
    intro l hl hlm hlk
    have hle : l∣t+1 := by rw [hm];exact dvd_mul_of_dvd_right hlm _
    have hl3 : l∣3 := by
      rcases hred with ⟨_,_⟩|⟨_,_,_⟩
      · rw [show t+1=2*K+3 by omega] at hle
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hlk 2)).mp hle
      rw [show t+1=K+3 by omega] at hle
      exact (Nat.dvd_add_right hlk).mp hle
    have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3
    subst l
    omega
  have hmj : M.Coprime J := by
    apply Nat.coprime_of_dvd
    intro l hl hlm hlj
    have hle : l∣t+1 := by rw [hm];exact dvd_mul_of_dvd_right hlm _
    exact hl.not_dvd_one ((Nat.dvd_add_right (hlj.trans hjt)).mp hle)
  obtain ⟨s,hbs⟩ : ∃ s : ℕ, s*B+K=J*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h] at heb
      exact ⟨1,by linarith only [heb,h']⟩
    rw [h] at heb
    exact ⟨2,by omega⟩
  have hsB (l : ℕ) (hl : l.Prime) (hlb : l∣B) : l∣K := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hlb s)).mp
    rw [hbs]
    exact dvd_mul_of_dvd_right (dvd_pow (hsb l hl hlb) (by decide)) _
  have rank (l m v w : ℕ) (h : B^l*K^m=B^v*K^w) : l=v ∧ m=w := by
    have hkb : K<B := by
      have hh' := Nat.mul_le_mul_left t (show 4≤(x+1)^2 by nlinarith)
      rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩
    · exact centerRankSymbol107 hx hxy hs ht (by omega) hB hk hkb h
    exact oddRank108 (X:=x+1) hk hkb (by omega) hk3 (by rw [show K+2=t by omega];omega) h
  have hr := isolate108 ha hc hb hk hj (by omega) hm hac hmk hmj hkj hk3
    (fun p hp h => (hsA p hp h).2) (fun p hp h => (hsC p hp h).2) hsB rank hn
  obtain ⟨m,n,d,hpos,hrel⟩ := hr
  obtain ⟨U,V,hu,hv,hprod,hu',hv',_⟩ := blocks108 ha hc hac
    (fun p hp h => (hsA p hp h).2) (fun p hp h => (hsC p hp h).2) hpos hrel
  exact ⟨A,C,U,V,m,n,d,ha,hc,hu,hv,hpos,hprod,hu',hv',hea,hec⟩

theorem shortThree109 {A U m d : ℕ} (ha : 1<A) (hd : 0<d) (he : A^m=U^d) :
    ∃ a u : ℕ, 0<a ∧ 2^a≤A ∧ U^a=A^u := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : A≠1)
  have he' := congrArg (fun z : ℕ => z.factorization p) he
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he'
  have ha0 : A≠0 := by omega
  refine ⟨A.factorization p,U.factorization p,?_,?_,?_⟩
  · exact (hp.factorization_pos_of_dvd ha0 hpa)
  · exact (Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd A p))
  apply (Nat.pow_left_inj hd.ne').mp
  rw [←pow_mul,mul_comm _ d,pow_mul,←he,←pow_mul,he', mul_comm d _,pow_mul]

theorem liftThree109 {X M d : ℕ} (hx : 0<X) (hm : 1<M) (hd : 0<d)
    (hs : ∀ p : ℕ, p.Prime → p∣X → p∣M-1) (h4 : 2∣X → 4∣M-1)
    (hxM : X∣M^d-1) : X∣(M-1)*(2*d) := by
  have ht := Nat.one_lt_pow hd.ne' hm
  have hpos : 0<M-1 := by omega
  apply (Nat.factorization_prime_le_iff_dvd hx.ne' (by positivity)).mp
  intro p hp
  by_cases h : p∣X
  · have hh := hs p hp h
    have hu : ¬p∣M := fun h =>
      hp.not_dvd_one ((Nat.dvd_sub_iff_right hm.le h).mp hh)
    have hv := (Nat.factorization_le_iff_dvd hx.ne' (by omega)).mpr hxM p
    have he := Nat.pow_sub_one_dvd_pow_sub_one M (dvd_mul_left d 2)
    have hv2 := Nat.one_lt_pow (by omega : 2*d≠0) hm
    have ht2 := (Nat.factorization_le_iff_dvd hx.ne' (by omega)).mpr (hxM.trans he) p
    rw [Nat.factorization_mul hpos.ne' (by omega),Finsupp.add_apply]
    rcases hp.eq_two_or_odd with rfl|ho
    · have hq := padicValNat.pow_two_sub_pow hm hh hu (by omega : 2*d≠0) (even_two_mul d)
      rw [one_pow,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
        ←Nat.factorization_def _ hp,←Nat.factorization_def _ hp] at hq
      have h2 : (M+1).factorization 2 ≤ 1 := by
        by_contra! h'
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : M+1≠0)).mpr
          (show 2≤(M+1).factorization 2 by omega)
        norm_num at this
        specialize h4 h
        omega
      omega
    letI : Fact p.Prime := ⟨hp⟩
    have hq := padicValNat.pow_sub_pow (Nat.odd_iff.mpr ho) hm hh hu (by omega : 2*d≠0)
    rw [one_pow,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
      ←Nat.factorization_def _ hp] at hq
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  exact Nat.zero_le _

end Stage109
