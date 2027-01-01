import Big93

namespace Stage93

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private def bound (X Y z l m u : ℤ) : Prop :=
  l*Y^26 + m*(X^4*Y^24) ≤ 2^27*z ∧ 2^27*z ≤ u*Y^26

private theorem join {X Y z l m u w p q r : ℤ}
    (h : bound X Y z l m u) (k : bound X Y w p q r) :
    bound X Y (z+w) (l+p) (m+q) (u+r) := by
  unfold bound at *
  rw [mul_add, add_mul, add_mul, add_mul]
  constructor
  · linarith only [h.1,k.1]
  · exact add_le_add h.2 k.2

private theorem weight {X Y : ℤ} (hx : 0 < X) (hy : X^2 ≤ Y)
    {i j k : ℕ} (h : i+2*j ≤ 2*k) : X^i*Y^j ≤ Y^k := by
  have hY : 1 ≤ Y := by nlinarith
  have h2 : (X^i*Y^j)^2 ≤ (Y^k)^2 := by
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul, mul_comm i 2, mul_comm j 2, mul_comm k 2, pow_mul]
    calc
      _ ≤ Y^i*Y^(2*j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy _) (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ hY h
  nlinarith [show 0 ≤ Y^k by positivity]

private theorem lowerWeight {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    {i j : ℕ} (h : i+2*j < 52) : 2^27 * (X^i*Y^j) ≤ Y^26 := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  calc
    _ ≤ X*(X^i*Y^j) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = X^(i+1)*Y^j := by rw [pow_succ'];ring
    _ ≤ _ := weight hX hy (by omega)

private theorem lowP {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (i j : ℕ) (c : ℤ) (hc : 0 ≤ c) (h : i+2*j < 52) :
    bound X Y (c*X^i*Y^j) 0 0 c := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  unfold bound
  rw [zero_mul,zero_mul,add_zero,show (2:ℤ)^27*(c*X^i*Y^j)=c*(2^27*(X^i*Y^j)) by ring]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (lowerWeight hx hy h) hc⟩

private theorem lowN {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (i j : ℕ) (c : ℤ) (hc : c ≤ 0) (h : i+2*j < 52) :
    bound X Y (c*X^i*Y^j) c 0 0 := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  unfold bound
  rw [zero_mul,zero_mul,add_zero,show (2:ℤ)^27*(c*X^i*Y^j)=c*(2^27*(X^i*Y^j)) by ring]
  exact ⟨mul_le_mul_of_nonpos_left (lowerWeight hx hy h) hc,
    mul_nonpos_of_nonpos_of_nonneg hc (by positivity)⟩

private theorem high {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (i j : ℕ) (c : ℤ) (hc : 0 ≤ c) (h : i+2*j ≤ 52) :
    bound X Y (c*X^i*Y^j) 0 0 (2^27*c) := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  unfold bound
  rw [zero_mul,zero_mul,add_zero, show (2:ℤ)^27*(c*X^i*Y^j)=2^27*c*(X^i*Y^j) by ring]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (weight hX hy h) (by positivity)⟩

private theorem negHigh {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (i j : ℕ) (c : ℤ) (hc : c ≤ 0) (h : i+2*j ≤ 48) :
    bound X Y (c*X^(i+4)*Y^j) 0 (2^27*c) 0 := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  unfold bound
  rw [zero_mul,zero_add,pow_add,show (2:ℤ)^27*(c*(X^i*X^4)*Y^j)=2^27*c*(X^4*(X^i*Y^j)) by ring]
  have hn : (2:ℤ)^27*c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
  exact ⟨mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (weight hX hy h) (by positivity)) hn,
    mul_nonpos_of_nonpos_of_nonneg hn (by positivity)⟩

private theorem top {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (c : ℤ) (hc : 0 ≤ c) :
    bound X Y (c*X^4*Y^24) 0 (2^27*c) (2^27*c) := by
  exact ⟨by ring_nf;exact le_rfl,(high hx hy 4 24 c hc (by decide)).2⟩

private theorem lead {X Y : ℤ} (c : ℤ) :
    bound X Y (c*X^0*Y^26) (2^27*c) 0 (2^27*c) := by
  unfold bound
  simp only [pow_zero,mul_one,zero_mul,add_zero,←mul_assoc]
  exact ⟨le_rfl,le_rfl⟩

private theorem finish {X Y z l m u : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (h : bound X Y z l m u) (hl : 0 < l) (hm : 0 < m) (hu : u < 2^27*2^150) :
    0 < z ∧ z < 2^150 * Y^26 := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hp := lt_of_lt_of_le (show 0 < l*Y^26 + m*(X^4*Y^24) by positivity) h.1
  have hq := h.2.trans_lt (mul_lt_mul_of_pos_right hu (by positivity))
  rw [mul_assoc] at hq
  exact ⟨pos_of_mul_pos_right hp (by positivity),lt_of_mul_lt_mul_left hq (by positivity)⟩

/-- The terms of weight below 52 gain a factor of 2^27.
    The coefficient of X⁴Y²⁴ dominates all negative terms of weight 52. -/
theorem size93 {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y) :
    0 < big93 X Y ∧ big93 X Y < 2^150*Y^26 := by
  have h := (join
    (join
      (join
        (join
          (join
            (join
              (join
                (lowP hx hy 48 0 (530127131933019501472718700) (by decide) (by decide))
                (join
                  (lowN hx hy 50 0 (-5613651539993168074118292) (by decide) (by decide))
                  (high hx hy 52 0 (15175428323814679963525) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 43 1 (3962294971558850054260072987200) (by decide) (by decide))
                  (lowP hx hy 45 1 (78993178133159225590306182720) (by decide) (by decide)))
                (join
                  (lowN hx hy 47 1 (-11067378793599421455317223600) (by decide) (by decide))
                  (lowP hx hy 49 1 (55701638127395560615418200) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowP hx hy 38 2 (2861954097888624754992286002739200) (by decide) (by decide))
                  (lowP hx hy 40 2 (461225922873547421079054962480160) (by decide) (by decide)))
                (join
                  (lowN hx hy 42 2 (-64483700416090721483660753025600) (by decide) (by decide))
                  (lowN hx hy 44 2 (-2660922830885647815737474212800) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 46 2 (98281464496622977781790531400) (by decide) (by decide))
                  (negHigh hx hy 44 2 (-193679395616625005924781000) (by decide) (by decide)))
                (join
                  (lowP hx hy 33 3 (2488909355497426934699484265971763200) (by decide) (by decide))
                  (lowN hx hy 35 3 (-152788230450954627418305845821244160) (by decide) (by decide))))))
          (join
            (join
              (join
                (lowN hx hy 37 3 (-49428934820470254020750997734073600) (by decide) (by decide))
                (join
                  (lowN hx hy 39 3 (-10233115653131454954425957734852800) (by decide) (by decide))
                  (lowP hx hy 41 3 (350236785955641994020180768578400) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 43 3 (27864694059229528176225799018000) (by decide) (by decide))
                  (lowN hx hy 45 3 (-393402060542422298046364734000) (by decide) (by decide)))
                (join
                  (lowP hx hy 28 4 (3222378102567378027672523766508965683200) (by decide) (by decide))
                  (lowN hx hy 30 4 (-19025449359960822222113321026892267520) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 32 4 (-30915301167729478474249701388393569600) (by decide) (by decide))
                  (lowP hx hy 34 4 (1154860762695862475246719541180299200) (by decide) (by decide)))
                (join
                  (lowP hx hy 36 4 (489592801733967413340449824913072400) (by decide) (by decide))
                  (lowP hx hy 38 4 (98578000670563869103543307590212000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 40 4 (-16611570659143680877737198734000) (by decide) (by decide))
                  (lowN hx hy 42 4 (-139286166621380659776446726868000) (by decide) (by decide)))
                (join
                  (high hx hy 44 4 (647754642456061530585224846250) (by decide) (by decide))
                  (lowN hx hy 23 5 (-215831835784130050596290051405630206771200) (by decide) (by decide)))))))
        (join
          (join
            (join
              (join
                (lowP hx hy 25 5 (10757307049623717532427453760114980880384) (by decide) (by decide))
                (join
                  (lowN hx hy 27 5 (-37829219695915064248202347844604040550400) (by decide) (by decide))
                  (lowN hx hy 29 5 (-1575957920694917192731340588091774412800) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 31 5 (196547146179565032341050235587807910400) (by decide) (by decide))
                  (lowN hx hy 33 5 (-10736391353631699368197812823190784000) (by decide) (by decide)))
                (join
                  (lowN hx hy 35 5 (-2740506332809423958642243059230384000) (by decide) (by decide))
                  (lowN hx hy 37 5 (-591265808967971981332122302284616000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 39 5 (-7770275922710236678532994033690000) (by decide) (by decide))
                  (lowP hx hy 41 5 (348582240919316849158921299120000) (by decide) (by decide)))
                (join
                  (lowP hx hy 16 6 (50036131880382881213343571574342592000000000) (by decide) (by decide))
                  (lowP hx hy 18 6 (3160821627339302884225270334232598187212800) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 20 6 (414284774651909692381039324177611119738880) (by decide) (by decide))
                  (lowP hx hy 22 6 (2073985454930336543155027345175480736153600) (by decide) (by decide)))
                (join
                  (lowP hx hy 24 6 (34592990582325880489569098200338220876800) (by decide) (by decide))
                  (lowP hx hy 26 6 (207204843292756651310607871261396525670400) (by decide) (by decide))))))
          (join
            (join
              (join
                (join
                  (lowP hx hy 28 6 (7948128808348682142564617448983918400000) (by decide) (by decide))
                  (lowN hx hy 30 6 (-306126069596472237688634053744766304000) (by decide) (by decide)))
                (join
                  (lowP hx hy 32 6 (87828356841223149682435881002273016000) (by decide) (by decide))
                  (lowP hx hy 34 6 (11814515895379056079970787259895260000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 36 6 (2391258065367599634481067245879230000) (by decide) (by decide))
                  (lowP hx hy 38 6 (40155843783715194721705800406335000) (by decide) (by decide)))
                (join
                  (negHigh hx hy 36 6 (-408045551969063561716244221717500) (by decide) (by decide))
                  (lowP hx hy 11 7 (28582955018869060077677878246170624000000000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 13 7 (-19280709560377625521100714970146334454579200) (by decide) (by decide))
                  (lowN hx hy 15 7 (-339884174401706843887925705301872928860405760) (by decide) (by decide)))
                (join
                  (lowN hx hy 17 7 (-72597276546560409012063867006031587395174400) (by decide) (by decide))
                  (lowN hx hy 19 7 (-6344158801077026792552161437616995602227200) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 21 7 (-9968377485203906484031374191002854224486400) (by decide) (by decide))
                  (lowP hx hy 23 7 (109953877461768053301709044293526164736000) (by decide) (by decide)))
                (join
                  (lowN hx hy 25 7 (-796530135940929846849570653794891434624000) (by decide) (by decide))
                  (lowP hx hy 27 7 (20347163063617057943217563542111904448000) (by decide) (by decide))))))))
      (join
        (join
          (join
            (join
              (join
                (lowP hx hy 29 7 (2250093018867385574998426365773759040000) (by decide) (by decide))
                (join
                  (lowN hx hy 31 7 (-573683392010953403692928389319095520000) (by decide) (by decide))
                  (lowN hx hy 33 7 (-39113894362903407667172322342287820000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 35 7 (-7281471505620679276247797664637810000) (by decide) (by decide))
                  (lowN hx hy 37 7 (-91773764904323604932761501306170000) (by decide) (by decide)))
                (join
                  (lowN hx hy 6 8 (-145306705898619290398859202392653824000000000) (by decide) (by decide))
                  (lowP hx hy 8 8 (112564685776330375005932514129299224087756800) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 10 8 (-284540609803013495316790203748422595054141440) (by decide) (by decide))
                  (lowP hx hy 12 8 (99419098438617362472303627294927391299993600) (by decide) (by decide)))
                (join
                  (lowP hx hy 14 8 (1101512954526344977757478092442070304263372800) (by decide) (by decide))
                  (lowP hx hy 16 8 (134780925795225625670311042586077640861721600) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 18 8 (41785041561714297576008253443815222326912000) (by decide) (by decide))
                  (lowP hx hy 20 8 (30877882180255070426882753457280624293984000) (by decide) (by decide)))
                (join
                  (lowN hx hy 22 8 (-3954348846308438210820234702655176140160000) (by decide) (by decide))
                  (lowP hx hy 24 8 (1979748178936658032548937824907956288000000) (by decide) (by decide))))))
          (join
            (join
              (join
                (lowN hx hy 26 8 (-281840617756908019030946007380523007680000) (by decide) (by decide))
                (join
                  (lowN hx hy 28 8 (-20311210307577892107681517850391743240000) (by decide) (by decide))
                  (lowP hx hy 30 8 (1541184866318396284417684163976249360000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 32 8 (95393094589067027322959537718766927500) (by decide) (by decide))
                  (lowP hx hy 34 8 (16999026351589810713666000999837487500) (by decide) (by decide)))
                (join
                  (high hx hy 36 8 (102177006792180129461183652842596875) (by decide) (by decide))
                  (lowN hx hy 1 9 (-50313503844355927925454492536635392000000000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 3 9 (-110998131379113805336712602625628184982323200) (by decide) (by decide))
                  (lowP hx hy 5 9 (180042521179515165995574504126076728241029120) (by decide) (by decide)))
                (join
                  (lowN hx hy 7 9 (-186827982144192228979958629878908803901030400) (by decide) (by decide))
                  (lowP hx hy 9 9 (777259653259560309959879147974697135819980800) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 11 9 (-260287356144090428661539589876537667673702400) (by decide) (by decide))
                  (lowN hx hy 13 9 (-2145642123495054302482378081952513095391232000) (by decide) (by decide)))
                (join
                  (lowP hx hy 15 9 (599176854856726129794168035915672434051584000) (by decide) (by decide))
                  (lowP hx hy 17 9 (105040113551288368502048438863638686347008000) (by decide) (by decide)))))))
        (join
          (join
            (join
              (join
                (lowN hx hy 19 9 (-60003605987401441107492791693856058659840000) (by decide) (by decide))
                (join
                  (lowP hx hy 21 9 (23888651246306540878281597522889596576000000) (by decide) (by decide))
                  (lowN hx hy 23 9 (-3453077182429985409679349573223886257600000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 25 9 (1359237261026796506601836712103509308480000) (by decide) (by decide))
                  (lowP hx hy 27 9 (58227374234422077234223404150554048880000) (by decide) (by decide)))
                (join
                  (lowN hx hy 29 9 (-2638125323329070047645639255440682800000) (by decide) (by decide))
                  (lowP hx hy 31 9 (7193304016468989621596845396060500000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 33 9 (-30252591516161439150866447355164025000) (by decide) (by decide))
                  (lowP hx hy 0 10 (20058594773684762420173519068346905521553408) (by decide) (by decide)))
                (join
                  (lowP hx hy 2 10 (192053678503935364745304358175995483914240000) (by decide) (by decide))
                  (lowP hx hy 4 10 (151560423223307934924679078593063470845132800) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 6 10 (1348153372832073446058894490768576767826329600) (by decide) (by decide))
                  (lowN hx hy 8 10 (-1961076092716742080209707909467351116020736000) (by decide) (by decide)))
                (join
                  (lowP hx hy 10 10 (1555081384109373653873715635625993418205184000) (by decide) (by decide))
                  (lowP hx hy 12 10 (2620181500124490839536719860824599422739456000) (by decide) (by decide))))))
          (join
            (join
              (join
                (join
                  (lowN hx hy 14 10 (-3373064193742250594785916813262528895215360000) (by decide) (by decide))
                  (lowN hx hy 16 10 (-682080193828291560407648436364707693784320000) (by decide) (by decide)))
                (join
                  (lowN hx hy 18 10 (-21181612668321248317130262931028901974400000) (by decide) (by decide))
                  (lowN hx hy 20 10 (-82293233481084335213925274716011324313600000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 22 10 (7122262359550971092961121916046018999200000) (by decide) (by decide))
                  (lowN hx hy 24 10 (-3878768544539547099978848715569342163000000) (by decide) (by decide)))
                (join
                  (lowN hx hy 26 10 (-27656283340548723764501063957064268800000) (by decide) (by decide))
                  (lowP hx hy 28 10 (11484178231997022636761123315156681400000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 30 10 (-525126179586829378028742135577140750000) (by decide) (by decide))
                  (high hx hy 32 10 (26565833436045001653882889483743937500) (by decide) (by decide)))
                (join
                  (lowP hx hy 1 11 (324727192610527654240013882937566855076249600) (by decide) (by decide))
                  (lowP hx hy 3 11 (509717828849130727070080705658227562618880000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 5 11 (-1784504691156273396602149103803567383453696000) (by decide) (by decide))
                  (lowP hx hy 7 11 (2286793332335952440031110968568556353562624000) (by decide) (by decide)))
                (join
                  (lowN hx hy 9 11 (-4092281944962021784611017461281297546408960000) (by decide) (by decide))
                  (lowN hx hy 11 11 (-2349539993479865264023001168067082593338880000) (by decide) (by decide)))))))))
    (join
      (join
        (join
          (join
            (join
              (join
                (lowP hx hy 13 11 (7913108010440896061886202894254156232419840000) (by decide) (by decide))
                (join
                  (lowP hx hy 15 11 (528027477694650831386822037663376007815680000) (by decide) (by decide))
                  (lowP hx hy 17 11 (9625132238790933318816598449124512316800000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 19 11 (199455082891078131056083409468262377024000000) (by decide) (by decide))
                  (lowN hx hy 21 11 (-23594661807960742413740686879902738624000000) (by decide) (by decide)))
                (join
                  (lowP hx hy 23 11 (7324660051375322137374800021735136054000000) (by decide) (by decide))
                  (lowN hx hy 25 11 (-426111573054535373418991971425441476200000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 27 11 (-43290190388681849131479383160160741500000) (by decide) (by decide))
                  (lowP hx hy 29 11 (793289662195600134733491607926064500000) (by decide) (by decide)))
                (join
                  (lowN hx hy 0 12 (-149212142730700062604285330301659262539776000) (by decide) (by decide))
                  (lowN hx hy 2 12 (-1261099871663690618352664309679348590737408000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 4 12 (-603774017462422363105825715180297971376640000) (by decide) (by decide))
                  (lowN hx hy 6 12 (-5675800474498418441916179824894933285678080000) (by decide) (by decide)))
                (join
                  (lowP hx hy 8 12 (8592854783626319122540460583029367716728320000) (by decide) (by decide))
                  (lowN hx hy 10 12 (-912021989207843780593097690284942811351040000) (by decide) (by decide))))))
          (join
            (join
              (join
                (lowN hx hy 12 12 (-10987996739547194209140035925005824226719680000) (by decide) (by decide))
                (join
                  (lowP hx hy 14 12 (2961207738587822911604205245137236568992000000) (by decide) (by decide))
                  (lowP hx hy 16 12 (791502177303804025630304049334602124646000000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 18 12 (-199015666609163126269505253385351315362000000) (by decide) (by decide))
                  (lowP hx hy 20 12 (73237315780940909132319402434037203713500000) (by decide) (by decide)))
                (join
                  (lowN hx hy 22 12 (-10532222151481597251095419697117618805000000) (by decide) (by decide))
                  (lowP hx hy 24 12 (1765165180344870524333316664816241775000000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowP hx hy 26 12 (105573069469179626701813314730583332500000) (by decide) (by decide))
                  (negHigh hx hy 24 12 (-537178079658852348004744512680590312500) (by decide) (by decide)))
                (join
                  (lowN hx hy 1 13 (-879564141550945858411389190016057493381120000) (by decide) (by decide))
                  (lowN hx hy 3 13 (-701908980858296714830923857148752172994560000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 5 13 (7203912468979767723974869918486694297303040000) (by decide) (by decide))
                  (lowN hx hy 7 13 (-9064418013689706836887613120907140369226240000) (by decide) (by decide)))
                (join
                  (lowP hx hy 9 13 (7069494594733323550596646642850003696563200000) (by decide) (by decide))
                  (lowP hx hy 11 13 (11219649930294684108427284435683577367507200000) (by decide) (by decide)))))))
        (join
          (join
            (join
              (join
                (lowN hx hy 13 13 (-10235416215493742376979489131721586308576000000) (by decide) (by decide))
                (join
                  (lowN hx hy 15 13 (-1792143878711886738165925522637237738952000000) (by decide) (by decide))
                  (lowP hx hy 17 13 (48170694147257602131701752475325693000000000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 19 13 (-193674720781677382217219183891106631320000000) (by decide) (by decide))
                  (lowP hx hy 21 13 (15232532019695257630859560337896292670000000) (by decide) (by decide)))
                (join
                  (lowN hx hy 23 13 (-3769890763421735100118438742548874092500000) (by decide) (by decide))
                  (lowN hx hy 25 13 (-151229979320965878832639515877616591400000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowP hx hy 0 14 (484093819951832306674039976591172718417920000) (by decide) (by decide))
                  (lowP hx hy 2 14 (3529128135713089457029009047246454351518720000) (by decide) (by decide)))
                (join
                  (lowP hx hy 4 14 (346598649359637387719048082897292612108800000) (by decide) (by decide))
                  (lowP hx hy 6 14 (13406049528464969318087945402385999906144000000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 8 14 (-16526616745068103904280652520485644861369600000) (by decide) (by decide))
                  (lowN hx hy 10 14 (-6093289124395928697859206179842736538208000000) (by decide) (by decide)))
                (join
                  (lowP hx hy 12 14 (16083909912755089273958170473407663193000000000) (by decide) (by decide))
                  (lowP hx hy 14 14 (347594264179082486357061068462046510540000000) (by decide) (by decide))))))
          (join
            (join
              (join
                (join
                  (lowN hx hy 16 14 (-364605572207889269566109524891976691330000000) (by decide) (by decide))
                  (lowP hx hy 18 14 (278758331199613906457644041194870757945000000) (by decide) (by decide)))
                (join
                  (lowN hx hy 20 14 (-25010501324696844729899487652076076175500000) (by decide) (by decide))
                  (lowP hx hy 22 14 (5294151607138559114281148250944446308750000) (by decide) (by decide))))
              (join
                (join
                  (high hx hy 24 14 (103466201987852772261117679686622123125000) (by decide) (by decide))
                  (lowP hx hy 1 15 (1276136279667096916969033438078375307596800000) (by decide) (by decide)))
                (join
                  (lowN hx hy 3 15 (-253454561783991537739989464421624527654400000) (by decide) (by decide))
                  (lowN hx hy 5 15 (-15603355020999429569433982990172725988544000000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowP hx hy 7 15 (17117937250310021293080130817074839077792000000) (by decide) (by decide))
                  (lowN hx hy 9 15 (-2957974119045732864984747385072769490480000000) (by decide) (by decide)))
                (join
                  (lowN hx hy 11 15 (-17388769623568959716015123551719630111480000000) (by decide) (by decide))
                  (lowP hx hy 13 15 (4968466684033191532146810808325864080920000000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 15 15 (1302879603513302142417780860342333004516000000) (by decide) (by decide))
                  (lowN hx hy 17 15 (-182485809105833579183450584540544565135000000) (by decide) (by decide)))
                (join
                  (lowP hx hy 19 15 (60565646368361565996907170238336924357500000) (by decide) (by decide))
                  (lowN hx hy 21 15 (-5561360338892547332078848874265022372500000) (by decide) (by decide))))))))
      (join
        (join
          (join
            (join
              (join
                (lowN hx hy 0 16 (-894412881940569012668482291274355299548800000) (by decide) (by decide))
                (join
                  (lowN hx hy 2 16 (-5450738950882194718095145394121189075216000000) (by decide) (by decide))
                  (lowP hx hy 4 16 (2030978679187805005977044807437771298108000000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 6 16 (-18741077650572831003256052694758232940080000000) (by decide) (by decide))
                  (lowP hx hy 8 16 (15483566315698484365450214189240506738920000000) (by decide) (by decide)))
                (join
                  (lowP hx hy 10 16 (12469786775740901828552132215836740246544000000) (by decide) (by decide))
                  (lowN hx hy 12 16 (-10014317814073799546580198552836613135885000000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 14 16 (-1594098164275403901521506261024381836030000000) (by decide) (by decide))
                  (lowP hx hy 16 16 (108968339654382638668584597890186225691562500) (by decide) (by decide)))
                (join
                  (lowN hx hy 18 16 (-103505775610077353555320455053948180123437500) (by decide) (by decide))
                  (high hx hy 20 16 (2776733274489991495652902548956073929296875) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 1 17 (-1030749166737967108999189303437113912800000000) (by decide) (by decide))
                  (lowP hx hy 3 17 (1723469482722343426711879351870117112640000000) (by decide) (by decide)))
                (join
                  (lowP hx hy 5 17 (19762313193974828207697605243802500391648000000) (by decide) (by decide))
                  (lowN hx hy 7 17 (-17032832291726429944604889403148482015560000000) (by decide) (by decide))))))
          (join
            (join
              (join
                (lowN hx hy 9 17 (-4279298688784410125829670682957010863880000000) (by decide) (by decide))
                (join
                  (lowP hx hy 11 17 (11646686624424946872934796184509468724465000000) (by decide) (by decide))
                  (lowN hx hy 13 17 (-39232558337186570325377853463649979075000000) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 15 17 (-298056064437227291805365790733055680443750000) (by decide) (by decide))
                  (lowP hx hy 17 17 (92246469057013691788584790380192914653125000) (by decide) (by decide)))
                (join
                  (lowP hx hy 0 18 (1028981400962817812532400882265194832246400000) (by decide) (by decide))
                  (lowP hx hy 2 18 (5011794896519776929042918500830771788240000000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 4 18 (-4818922964205648279724289234142913333680000000) (by decide) (by decide))
                  (lowP hx hy 6 18 (15374084177530759823511894714489490674540000000) (by decide) (by decide)))
                (join
                  (lowN hx hy 8 18 (-6167207424532534250387927619216529378237500000) (by decide) (by decide))
                  (lowN hx hy 10 18 (-9079780834889798204472222182171513231475000000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 12 18 (2031475477344050966373903473039497701150000000) (by decide) (by decide))
                  (lowP hx hy 14 18 (556847482270742577283798406704637175890625000) (by decide) (by decide)))
                (join
                  (negHigh hx hy 12 18 (-38601441526207245721710905480332069968750000) (by decide) (by decide))
                  (lowP hx hy 1 19 (405021054679773087503969555774922465840000000) (by decide) (by decide)))))))
        (join
          (join
            (join
              (join
                (lowN hx hy 3 19 (-1945397954249012503366500731746874706900000000) (by decide) (by decide))
                (join
                  (lowN hx hy 5 19 (-14719257368381065984995397890447612737100000000) (by decide) (by decide))
                  (lowP hx hy 7 19 (8656526106167796162716311198018275817725000000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 9 19 (4952392961877005836094493659686357543687500000) (by decide) (by decide))
                  (lowN hx hy 11 19 (-2896322540555848559079437850920103015468750000) (by decide) (by decide)))
                (join
                  (lowN hx hy 13 19 (-442003120771440931969599838168526167593750000) (by decide) (by decide))
                  (lowN hx hy 0 20 (-754529491260761898387390271380654372225000000) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 2 20 (-2738861514027997459625076080127016175325000000) (by decide) (by decide))
                  (lowP hx hy 4 20 (4678751796372785003400836500463224039406250000) (by decide) (by decide)))
                (join
                  (lowN hx hy 6 20 (-6841904438000719820905449588975565884937500000) (by decide) (by decide))
                  (lowP hx hy 8 20 (4412773311594804192235428987374840343750000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 10 20 (2344764399623975198434279073016518437500000000) (by decide) (by decide))
                  (high hx hy 12 20 (167328577136922189607466116696231705441406250) (by decide) (by decide)))
                (join
                  (lowN hx hy 1 21 (-8961774252859644008277039718406589000000000) (by decide) (by decide))
                  (lowP hx hy 3 21 (962430558312084380510939419945216164750000000) (by decide) (by decide))))))
          (join
            (join
              (join
                (join
                  (lowP hx hy 5 21 (5992163392223552423952536712264294219375000000) (by decide) (by decide))
                  (lowN hx hy 7 21 (-1777178401267220330012774946243950870531250000) (by decide) (by decide)))
                (join
                  (lowN hx hy 9 21 (-1469592457383820952053850304727485748125000000) (by decide) (by decide))
                  (lowP hx hy 0 22 (344235931816612190344341855082926226875000000) (by decide) (by decide))))
              (join
                (join
                  (lowP hx hy 2 22 (821876943914996424878969025277661958937500000) (by decide) (by decide))
                  (lowN hx hy 4 22 (-2195921521414497465221288540109646630781250000) (by decide) (by decide)))
                (join
                  (lowP hx hy 6 22 (1275802190145109305824219508279941161171875000) (by decide) (by decide))
                  (high hx hy 8 22 (461501703974414895864383370538537210195312500) (by decide) (by decide)))))
            (join
              (join
                (join
                  (lowN hx hy 1 23 (-48021815130406925004886673911832445937500000) (by decide) (by decide))
                  (lowN hx hy 3 23 (-183858241613147352447854287309163101406250000) (by decide) (by decide)))
                (join
                  (lowN hx hy 5 23 (-1031314495821222348629665414545917257031250000) (by decide) (by decide))
                  (lowN hx hy 0 24 (-89291262784935901064431058510225028398437500) (by decide) (by decide))))
              (join
                (join
                  (lowN hx hy 2 24 (-104153318077915157112360653095675692773437500) (by decide) (by decide))
                  (top hx hy 410728954939070416321005118389963783251953125 (by decide)))
                (join
                  (lowP hx hy 1 25 (11725874559137796080903293189867330078125000) (by decide) (by decide))
                  (lead (X:=X) (Y:=Y) 10076031212019802954444411979957552460937500)))))))))
  exact finish hx hy h (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Stage93
#print axioms Stage93.size93
