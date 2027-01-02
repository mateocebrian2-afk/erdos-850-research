import IsolateStrip108

/-! A factor 3 shared with E occurs exactly once in the affected multiplier. -/
namespace Stage108
open Stage107
set_option maxHeartbeats 2300000

theorem rowStrip108 {A M t z d : ℕ} (hm : t+1=3*M) (hm3 : M%3=1)
    (he : 2*A=2*(t+1)+t*z*d) (hz : 3∣z → 3∣d) (ha : 3*M<A)
    (hs : ∀ p : ℕ, p.Prime → p∣A → p∣z ∧ p∣t+1) :
    ∃ a R : ℕ, A=3^a*R ∧ M<R ∧ (3∣z → 3∣3^a) ∧
      ∀ p : ℕ, p.Prime → p∣R → p∣M := by
  have hh (R : ℕ) (hR : R∣A) (hn : ¬3∣R) (p : ℕ) (hp : p.Prime) (hd : p∣R) : p∣M := by
    have hu := (hs p hp (hd.trans hR)).2
    rw [hm] at hu
    apply (hp.dvd_mul.mp hu).resolve_left
    intro hv
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hv
    exact hn (this ▸ hd)
  by_cases h : 3∣z
  · have h9 : 9∣t*z*d := mul_dvd_mul (dvd_mul_of_dvd_right h t) (hz h)
    have h3 : 3∣A := by omega
    obtain ⟨R,hR⟩ := h3
    refine ⟨1,R,by simpa using hR,by omega,by simp,hh R ?_ (by omega)⟩
    rw [hR]
    exact dvd_mul_left _ _
  refine ⟨0,A,by simp,by omega,fun hu => (h hu).elim,hh A (dvd_refl _) ?_⟩
  exact fun hv => h (hs 3 Nat.prime_three hv).1

theorem bothStrip108 {A C E B K J M a c R S : ℕ} (hb : 1<B)
    (hk : 1<K) (hj : 1<J) (hm : 0<M) (he : E=3*M)
    (hac : A.Coprime C) (hmK : M.Coprime K) (hmJ : M.Coprime J)
    (hkJ : K.Coprime J) (h3 : 3∣K)
    (hra : A=3^a*R) (hrc : C=3^c*S) (hr : M<R) (hs : M<S) (hd3 : 3∣3^a*3^c)
    (hsA : ∀ p : ℕ, p.Prime → p∣R → p∣M)
    (hsC : ∀ p : ℕ, p.Prime → p∣S → p∣M)
    (hsB : ∀ p : ℕ, p.Prime → p∣B → p∣K)
    (hrk : ∀ l m v w : ℕ, B^l*K^m=B^v*K^w → l=v ∧ m=w)
    (hn : ¬freeSix107 A C E B K J) : E∣A*C := by
  rw [hra,hrc] at hn hac ⊢
  have hc := Nat.Coprime.of_dvd (dvd_mul_left R (3^a)) (dvd_mul_left S (3^c)) hac
  obtain ⟨i,j,k,hk0,h⟩ := isolateStrip108 (by omega : 1<R) (by omega : 1<S) hb hk hj hm
    he hc hmK hmJ hkJ h3 hsA hsC hsB hrk hn
  obtain ⟨_,_,_,_,_,_,_,_,_,hv⟩ := blocks108 (by omega : 1<R) (by omega : 1<S) hc hsA hsC hk0 h
  have hd : M∣R*S := by simpa using hv 1 (by simp;omega) (by simp;omega)
  rw [he,mul_mul_mul_comm]
  exact mul_dvd_mul hd3 hd
end Stage108
