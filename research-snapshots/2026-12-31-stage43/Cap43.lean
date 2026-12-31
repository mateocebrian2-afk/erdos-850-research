import Weighted43

namespace Erdos850.N43
open Real Erdos850.N42
set_option maxHeartbeats 2000000

/-- Uniform bound on the descending exponent b; independent of c,p,t.
    Only the explicitly displayed weighted Matveev specialization is external. -/
theorem boundB (external : WeightedMatveev)
    {a b c d t u p q : ℕ} (hu : u=5 ∨ u=7) (hp : p.Prime) (hp101 : 101≤p)
    (ha : 2≤a) (hb : 1≤b) (hd : d<b) (ht : u<t) (htp : t<2*p)
    (htq : 3^t<q)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) :
    b<1000000000000 := by
  obtain ⟨hac, hM, hL, hLupper⟩ := positiveForm hu hp101 hb hd ht H1 H2
  let A : ℝ := (2:ℝ)^a*(p:ℝ)^b
  let T := t-u
  let E := c-a*u
  let M := b*u-d
  let L : ℝ := (E:ℝ)*Real.log 2-(T:ℝ)*Real.log 3-(M:ℝ)*Real.log p
  let P := Real.log (p:ℝ)
  have hLP : 0<L := hL
  have hLu : L≤7/A := hLupper
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hA0 : 0<A := by dsimp [A]; positivity
  have hAp : (p:ℝ)≤A := by
    have H : (p:ℝ)^1≤(p:ℝ)^b := pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hb
    have H2 : 1≤(2:ℝ)^a := one_le_pow₀ (by norm_num)
    calc
      _ = 1*(p:ℝ)^1 := by simp
      _ ≤ _ := by dsimp [A]; gcongr
  have hP1 : 1<P := by
    have half : (1/2:ℝ)<Real.log 2 := by
      have H := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹) (by norm_num : (2:ℝ)⁻¹≠1)
      rw [Real.log_inv] at H
      norm_num at H
      linarith
    have H := Real.log_le_log (by norm_num : 0<(2:ℝ)^2)
      (by exact_mod_cast (by omega : (2:ℕ)^2≤p) : (2:ℝ)^2≤(p:ℝ))
    rw [Real.log_pow] at H
    norm_num at H
    exact lt_of_lt_of_le (by linarith : 1<2*Real.log 2) H
  have hP0 : 0<P := by linarith
  have hL1 : L≤1 := by
    have h7 : (7:ℝ)≤A := le_trans (by exact_mod_cast (by omega : 7≤p)) hAp
    exact hLu.trans ((div_le_iff₀ hA0).mpr (by linarith))
  have hlogA : Real.log A=(a:ℝ)*Real.log 2+(b:ℝ)*P := by
    dsimp [A,P]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have haBound := dyadicSize hu ha (by
    rcases hu with rfl|rfl <;> omega) ht htp H1 H2
  have haPow : (2:ℝ)^a≤(p:ℝ)^2 := by
    have h8 : 8*p≤p^2 := by
      have J := Nat.mul_le_mul_right p (by omega : 8≤p)
      simpa [pow_two] using J
    exact_mod_cast haBound.le.trans h8
  have haLog := Real.log_le_log (by positivity : 0<(2:ℝ)^a) haPow
  rw [Real.log_pow,Real.log_pow] at haLog
  have hAheight : Real.log A≤((b:ℝ)+2)*P := by
    rw [hlogA]
    change (a:ℝ)*Real.log 2+(b:ℝ)*P≤((b:ℝ)+2)*P
    change (a:ℝ)*Real.log 2≤2*P at haLog
    linarith
  have hq0 : 0<q := by
    have : 0<3^t := by positivity
    omega
  have hAq : (q:ℝ)≤A := by
    have hN : 1≤2^a*p^b := by
      have : 0<2^a*p^b := by positivity
      omega
    dsimp [A]
    exact_mod_cast (by omega : q≤2^a*p^b)
  have hqheight : Real.log (q:ℝ)≤Real.log A :=
    Real.log_le_log (by exact_mod_cast hq0) hAq
  have htlog := Real.log_le_log (by positivity : 0<(3:ℝ)^t)
    (by exact_mod_cast htq.le : (3:ℝ)^t≤q)
  rw [Real.log_pow] at htlog
  have hTlog : (T:ℝ)*Real.log 3≤((b:ℝ)+2)*P := by
    have H : (T:ℝ)≤t := by exact_mod_cast Nat.sub_le t u
    have H' := mul_le_mul_of_nonneg_right H (Real.log_pos (by norm_num : (1:ℝ)<3)).le
    exact H'.trans (htlog.trans (hqheight.trans hAheight))
  have hu7 : u≤7 := by omega
  have hM7 : M≤7*b := by
    have h := Nat.mul_le_mul_left b hu7
    dsimp [M]
    omega
  have hM7R : (M:ℝ)≤7*(b:ℝ) := by exact_mod_cast hM7
  have hbR : 1≤(b:ℝ) := by exact_mod_cast hb
  have hMR : (M:ℝ)≤12*(b:ℝ) := by linarith
  have hT12 : (T:ℝ)*Real.log 3≤(12*(b:ℝ))*P := by
    exact hTlog.trans (mul_le_mul_of_nonneg_right (by linarith) hP0.le)
  have hE12 : (E:ℝ)*Real.log 2≤(12*(b:ℝ))*P := by
    have hmult := mul_le_mul_of_nonneg_right hM7R hP0.le
    have H : L≤P := by linarith
    have hev : (E:ℝ)*Real.log 2=L+(T:ℝ)*Real.log 3+(M:ℝ)*P := by dsimp [L,P]; ring
    rw [hev]
    calc
      _ ≤ P+((b:ℝ)+2)*P+(7*(b:ℝ))*P :=
        add_le_add (add_le_add H hTlog) hmult
      _ = (8*(b:ℝ)+3)*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP0.le
  have ML := external p E T M (12*(b:ℝ)) hp (by omega) hM (by linarith)
    hE12 hT12 hMR hLP
  change -(20000000000:ℝ)*P*Real.log (5*(12*(b:ℝ)))<Real.log L at ML
  have HUpper : Real.log L≤ (1-(b:ℝ))*P := by
    have H := Real.log_le_log hLP hLu
    rw [Real.log_div (by norm_num) hA0.ne'] at H
    rw [hlogA] at H
    have h7p : Real.log 7≤P := Real.log_le_log (by norm_num)
      (by exact_mod_cast (by omega : 7≤p))
    have h2a : 0≤(a:ℝ)*Real.log 2 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  have HH : -(20000000000:ℝ)*P*Real.log (60*(b:ℝ))<(1-(b:ℝ))*P := by
    have E' : 5*(12*(b:ℝ))=60*(b:ℝ) := by ring
    rw [E'] at ML
    exact ML.trans_le HUpper
  have HF : ((b:ℝ)-1)*P < (20000000000:ℝ)*Real.log (60*(b:ℝ))*P := by nlinarith
  have HG := (mul_lt_mul_right hP0).mp HF
  exact_mod_cast invertBound (by positivity : (0:ℝ)<b) (by linarith)

theorem newLogCap {d c : ℕ} (hc : 0<c) (hd : d<1000000000000)
    (H : (c:ℝ)≤64*(2:ℝ)^(100000*d^3)) :
    Real.log (c:ℝ)<(2:ℝ)^138*Real.log 2 := by
  have hcR : (0:ℝ)<c := by exact_mod_cast hc
  have L := Real.log_le_log hcR H
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at L
  have E : Real.log (64:ℝ)=6*Real.log 2 := by
    calc
      _ = Real.log ((2:ℝ)^6) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [E] at L
  push_cast at L
  have d40 : (d:ℝ)≤(2:ℝ)^40 := by
    have H : (d:ℝ)<1000000000000 := by exact_mod_cast hd
    exact H.le.trans (by norm_num)
  have D3 : (d:ℝ)^3≤(2:ℝ)^120 := by
    calc
      _ ≤ ((2:ℝ)^40)^3 := pow_le_pow_left₀ (by positivity) d40 _
      _ = _ := by rw [←pow_mul]
  have Q : 100000*(d:ℝ)^3≤(2:ℝ)^137 := by
    calc
      _ ≤ (2:ℝ)^17 * (2:ℝ)^120 := by gcongr; norm_num
      _ = _ := by rw [←pow_add]
  have E' : 6+(2:ℝ)^137 < (2:ℝ)^138 := by norm_num
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ (6+100000*(d:ℝ)^3)*Real.log 2 := by linarith
    _ < _ := mul_lt_mul_of_pos_right (lt_of_le_of_lt (add_le_add_left Q 6) E') hl2

/-- Joint cap: exponent b and d below 10^12, c below 2^(2^138).
    The last bound is expressed logarithmically to avoid gigantic numerals. -/
theorem effective43 (weighted : WeightedMatveev) (superelliptic : SuperellipticInputs)
    {a b c d t u p q : ℕ} (hu : u=5 ∨ u=7) (hp : p.Prime) (hp101 : 101≤p)
    (hpo : Odd p) (ha : 2≤a) (hb : 1≤b) (hd : 3≤d) (hdb : d<b)
    (hc : 0<c) (ht : u<t) (htp : t<2*p) (htq : 3^t<q)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) :
    b<1000000000000 ∧ d<1000000000000 ∧
      Real.log (c:ℝ)<(2:ℝ)^138*Real.log 2 := by
  have BB := boundB weighted hu hp hp101 ha hb hdb ht htp htq H1 H2
  have hq : 0<q := by
    have : 0<3^t := by positivity
    omega
  obtain ⟨_,CC⟩ := effectiveCaps superelliptic hu hd (by omega) hpo hq H2
  exact ⟨BB,hdb.trans BB,newLogCap hc (hdb.trans BB) CC⟩

end Erdos850.N43
#print axioms Erdos850.N43.boundB
#print axioms Erdos850.N43.newLogCap
#print axioms Erdos850.N43.effective43
