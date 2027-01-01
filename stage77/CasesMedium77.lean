import Cap77
namespace Stage77
open Cubic850 Stage75 Stage76
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 8000

theorem case12u3 {p q a c d t r : ℕ}
    (h : (p,q,a,12,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^9) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<147 at ht
  have cut0 : d<85 ∨ 126<d := by
    by_contra! hblock
    apply light77 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [4480, 3840, 480, -32, 3]
      [4480, 10560, 7920, 1848]
      (by decide +kernel) <;> omega
  have cut1 : d<106 ∨ 146<d := by
    by_contra! hblock
    apply light77 (j:=5) (k:=3) (v:=11) h hpmin hca (by decide) hh
      [14336, 13440, 1920, -160, 24, -3]
      [14336, 34944, 27456, 6864]
      (by decide +kernel) <;> omega
  omega

theorem case12u5 {p q a c d t r : ℕ}
    (h : (p,q,a,12,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^10) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<194 at ht
  have cut0 : d<111 ∨ 171<d := by
    by_contra! hblock
    apply light77 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [10752, 8960, 1120, -80, 10, -1]
      [10752, 35840, 43680, 22880, 4290]
      (by decide +kernel) <;> omega
  have cut1 : d<155 ∨ 193<d := by
    by_contra! hblock
    apply light77 (j:=7) (k:=5) (v:=14) h hpmin hca (by decide) hh
      [1622016, 2365440, 967680, 80640, -4480, 504, -60, 5]
      [1622016, 6420480, 9922560, 7441920, 2687360, 369512]
      (by decide +kernel) <;> omega
  omega

theorem case12u7 {p q a c d t r : ℕ}
    (h : (p,q,a,12,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^10) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<238 at ht
  have cut0 : d<155 ∨ 237<d := by
    by_contra! hblock
    apply light77 (j:=7) (k:=5) (v:=14) h hpmin hca (by decide) hh
      [540672, 473088, 64512, -5376, 896, -168, 28, -3]
      [540672, 2365440, 4085760, 3472896, 1447040, 235144]
      (by decide +kernel) <;> omega
  omega

theorem case12u9 {p q a c d t r : ℕ}
    (h : (p,q,a,12,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^10) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<294 at ht
  have cut0 : d<177 ∨ 291<d := by
    by_contra! hblock
    apply light77 (j:=8) (k:=6) (v:=15) h hpmin hca (by decide) hh
      [98402304, 84344832, 11354112, -946176, 161280, -32256, 6272, -1008, 99]
      [98402304, 527155200, 1165824000, 1360128000, 880992000, 299537280, 41602400]
      (by decide +kernel) <;> omega
  have cut1 : d<267 ∨ 293<d := by
    by_contra! hblock
    apply weighted75 (j:=12) (k:=10) (v:=23) h hpmin hca (by decide) hh
      [246566354944, 739699064832, 871788183552, 508543107072, 150555525120, 20074070016, 688816128, -18450432, 1153152, -91520, 7392, -504, 21]
      [246566354944, 1849247662080, 6142144020480, 11874811772928, 14765390954496, 12304492462080, 6936356044800, 2601133516800, 617769210240, 83349814080, 4808643120]
      (by decide +kernel) <;> omega
  omega

theorem case12u11 {p q a c d t r : ℕ}
    (h : (p,q,a,12,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^10) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<338 at ht
  have cut0 : d<221 ∨ 337<d := by
    by_contra! hblock
    apply light77 (j:=10) (k:=8) (v:=19) h hpmin hca (by decide) hh
      [11470897152, 15931801600, 6325862400, 527155200, -30750720, 3953664, -633600, 105600, -16200, 1980, -143]
      [11470897152, 79021735936, 235903123456, 398086520832, 414673459200, 272499701760, 110047956480, 24891799680, 2404321560]
      (by decide +kernel) <;> omega
  omega

theorem case12u13 {p q a c d t r : ℕ}
    (h : (p,q,a,12,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^10) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<382 at ht
  have cut0 : d<267 ∨ 381<d := by
    by_contra! hblock
    apply weighted75 (j:=12) (k:=10) (v:=23) h hpmin hca (by decide) hh
      [387461414912, 739699064832, 484326768640, 121081692160, 7169310720, -318636032, 32800768, -4392960, 640640, -91520, 11616, -1144, 65]
      [387461414912, 3258198261760, 12218243481600, 26880135659520, 38374930513920, 37095766163456, 24548668784640, 10959227136000, 3150777801600, 525129633600, 38374857840]
      (by decide +kernel) <;> omega
  omega

theorem case12u15 {p q a c d t r : ℕ}
    (h : (p,q,a,12,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^10) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<438 at ht
  have cut0 : d<311 ∨ 437<d := by
    by_contra! hblock
    apply weighted75 (j:=14) (k:=11) (v:=28) h hpmin hca (by decide) hh
      [149565525196800, 293148429385728, 198485915729920, 51778934538240, 3236183408640, -154103971840, 17336696832, -2607022080, 443555840, -78274560, 13453440, -2119936, 283920, -28560, 1615]
      [149565525196800, 1414889868361728, 6042758812794880, 15369625676021760, 25848915909672960, 30157068561285120, 24879581563060224, 14497500534865920, 5839271048765440, 1545689395261440, 241513968009600, 16832791709760]
      (by decide +kernel) <;> omega
  omega

theorem case18u3 {p q a c d t r : ℕ}
    (h : (p,q,a,18,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^16) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<186 at ht
  have cut0 : d<103 ∨ 179<d := by
    by_contra! hblock
    apply light77 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  have cut1 : d<173 ∨ 185<d := by
    by_contra! hblock
    apply light77 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [32256, 44800, 16800, 1200, -50, 3]
      [32256, 93184, 96096, 41184, 6006]
      (by decide +kernel) <;> omega
  omega

theorem case18u5 {p q a c d t r : ℕ}
    (h : (p,q,a,18,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^15) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<249 at ht
  have cut0 : d<133 ∨ 248<d := by
    by_contra! hblock
    apply light77 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [4480, 1280, -160, 32, -5]
      [4480, 12480, 11440, 3432]
      (by decide +kernel) <;> omega
  omega

theorem case18u7 {p q a c d t r : ℕ}
    (h : (p,q,a,18,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^16) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<334 at ht
  have cut0 : d<239 ∨ 331<d := by
    by_contra! hblock
    apply light77 (j:=7) (k:=6) (v:=13) h hpmin hca (by decide) hh
      [3514368, 4730880, 1774080, 134400, -6720, 672, -70, 5]
      [3514368, 17031168, 33707520, 34728960, 19535040, 5643456, 646646]
      (by decide +kernel) <;> omega
  omega

theorem case18u9 {p q a c d t r : ℕ}
    (h : (p,q,a,18,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^16) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<414 at ht
  have cut0 : d<307 ∨ 407<d := by
    by_contra! hblock
    apply light77 (j:=9) (k:=8) (v:=17) h hpmin hca (by decide) hh
      [318636032, 590413824, 369008640, 86102016, 4612608, -177408, 14784, -1440, 126, -7]
      [318636032, 2024275968, 5535129600, 8487198720, 7956748800, 4651637760, 1647455040, 320932800, 26075790]
      (by decide +kernel) <;> omega
  have cut1 : d<377 ∨ 413<d := by
    by_contra! hblock
    apply weighted75 (j:=11) (k:=9) (v:=22) h hpmin hca (by decide) hh
      [88059412480, 217947045888, 200740700160, 83641958400, 14760345600, 645765120, -21525504, 1647360, -158400, 15400, -1260, 63]
      [88059412480, 614214402048, 1874970279936, 3281197989888, 3618968371200, 2601133516800, 1213862307840, 353010977280, 57703717440, 4007202600]
      (by decide +kernel) <;> omega
  omega

theorem case18u11 {p q a c d t r : ℕ}
    (h : (p,q,a,18,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^16) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<482 at ht
  have cut0 : d<341 ∨ 481<d := by
    by_contra! hblock
    apply light77 (j:=10) (k:=8) (v:=19) h hpmin hca (by decide) hh
      [11470897152, 15931801600, 6325862400, 527155200, -30750720, 3953664, -633600, 105600, -16200, 1980, -143]
      [11470897152, 79021735936, 235903123456, 398086520832, 414673459200, 272499701760, 110047956480, 24891799680, 2404321560]
      (by decide +kernel) <;> omega
  omega

theorem case18u13 {p q a c d t r : ℕ}
    (h : (p,q,a,18,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^16) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<550 at ht
  have cut0 : d<377 ∨ 549<d := by
    by_contra! hblock
    apply weighted75 (j:=11) (k:=9) (v:=22) h hpmin hca (by decide) hh
      [17611882496, 24216338432, 9559080960, 796590080, -46858240, 6150144, -1025024, 183040, -31680, 4840, -572, 39]
      [17611882496, 138693574656, 481777680384, 968016265216, 1238491398144, 1044977117184, 580542842880, 204374776320, 41267983680, 3630054120]
      (by decide +kernel) <;> omega
  omega

theorem case18u15 {p q a c d t r : ℕ}
    (h : (p,q,a,18,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^16) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<618 at ht
  have cut0 : d<377 ∨ 617<d := by
    by_contra! hblock
    apply weighted75 (j:=11) (k:=9) (v:=22) h hpmin hca (by decide) hh
      [88059412480, 72649015296, 9559080960, -796590080, 140574720, -30750720, 7175168, -1647360, 348480, -62920, 8580, -663]
      [88059412480, 733094608896, 2700874874880, 5776871260160, 7900720988160, 7160028395520, 4296017037312, 1643884070400, 363551284800, 35345263800]
      (by decide +kernel) <;> omega
  omega

theorem case24u3 {p q a c d t r : ℕ}
    (h : (p,q,a,24,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^23) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<225 at ht
  have cut0 : d<142 ∨ 224<d := by
    by_contra! hblock
    apply light77 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  omega

theorem case24u5 {p q a c d t r : ℕ}
    (h : (p,q,a,24,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^23) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<331 at ht
  have cut0 : d<189 ∨ 330<d := by
    by_contra! hblock
    apply light77 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [4480, 1280, -160, 32, -5]
      [4480, 12480, 11440, 3432]
      (by decide +kernel) <;> omega
  omega

theorem case24u7 {p q a c d t r : ℕ}
    (h : (p,q,a,24,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^23) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<437 at ht
  have cut0 : d<283 ∨ 432<d := by
    by_contra! hblock
    apply light77 (j:=6) (k:=5) (v:=11) h hpmin hca (by decide) hh
      [473088, 387072, 48384, -3584, 504, -72, 7]
      [473088, 2042880, 3472896, 2894080, 1175720, 184756]
      (by decide +kernel) <;> omega
  have cut1 : d<377 ∨ 436<d := by
    by_contra! hblock
    apply light77 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [210862080, 393609216, 246005760, 56770560, 2956800, -107520, 8064, -640, 35]
      [210862080, 1131626496, 2546159616, 3101091840, 2196606720, 898611840, 194699232, 16997552]
      (by decide +kernel) <;> omega
  omega

theorem case24u9 {p q a c d t r : ℕ}
    (h : (p,q,a,24,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^23) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<531 at ht
  have cut0 : d<377 ∨ 530<d := by
    by_contra! hblock
    apply light77 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [42172416, 56229888, 21086208, 1622016, -84480, 9216, -1152, 128, -9]
      [42172416, 246005760, 606228480, 816076800, 646060800, 299537280, 74884320, 7726160]
      (by decide +kernel) <;> omega
  omega

theorem case24u11 {p q a c d t r : ℕ}
    (h : (p,q,a,24,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^23) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<625 at ht
  have cut0 : d<377 ∨ 624<d := by
    by_contra! hblock
    apply light77 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [23429120, 18743296, 2342912, -180224, 28160, -5120, 896, -128, 11]
      [23429120, 147603456, 395366400, 582912000, 510048000, 264297600, 74884320, 8914800]
      (by decide +kernel) <;> omega
  omega

theorem case24u13 {p q a c d t r : ℕ}
    (h : (p,q,a,24,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^23) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<719 at ht
  have cut0 : d<377 ∨ 718<d := by
    by_contra! hblock
    apply light77 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [70287360, 18743296, -2342912, 540672, -140800, 35840, -8064, 1408, -143]
      [70287360, 475611136, 1375875072, 2204928000, 2113056000, 1210204800, 383231520, 51705840]
      (by decide +kernel) <;> omega
  omega

theorem case24u15 {p q a c d t r : ℕ}
    (h : (p,q,a,24,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^23) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<825 at ht
  have cut0 : d<612 ∨ 822<d := by
    by_contra! hblock
    apply light77 (j:=13) (k:=12) (v:=25) h hpmin hca (by decide) hh
      [6231896883200, 14582638706688, 12759808868352, 5085431070720, 866834841600, 37150064640, -1238335488, 97763328, -10183680, 1164800, -131040, 13104, -1014, 45]
      [6231896883200, 61321865330688, 274032085696512, 734723708026880, 1314988454707200, 1653128343060480, 1494703543517184, 977738408165376, 458314878827520, 149776104192000, 32295472466400, 4110332859360, 232429536690]
      (by decide +kernel) <;> omega
  have cut1 : d<659 ∨ 824<d := by
    by_contra! hblock
    apply light77 (j:=14) (k:=13) (v:=27) h hpmin hca (by decide) hh
      [673044863385600, 1919424240025600, 2159352270028800, 1209237271216128, 346396093317120, 45182099128320, 1540298833920, -41912893440, 2750533632, -241274880, 23457280, -2257920, 194040, -12936, 495]
      [673044863385600, 6967260715417600, 32960502615244800, 94267037479600128, 181660436809646080, 248795815630602240, 248795815630602240, 183635006774968320, 99851534933889024, 39415079579166720, 10948633216435200, 2019935005171200, 220930391190600, 10763275468260]
      (by decide +kernel) <;> omega
  omega

theorem case30u3 {p q a c d t r : ℕ}
    (h : (p,q,a,30,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^29) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<273 at ht
  have cut0 : d<178 ∨ 272<d := by
    by_contra! hblock
    apply light77 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  omega

theorem case30u5 {p q a c d t r : ℕ}
    (h : (p,q,a,30,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^29) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<403 at ht
  have cut0 : d<237 ∨ 402<d := by
    by_contra! hblock
    apply light77 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [4480, 1280, -160, 32, -5]
      [4480, 12480, 11440, 3432]
      (by decide +kernel) <;> omega
  omega

theorem case30u7 {p q a c d t r : ℕ}
    (h : (p,q,a,30,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^29) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<521 at ht
  have cut0 : d<296 ∨ 520<d := by
    by_contra! hblock
    apply light77 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [32256, 8960, -1120, 240, -50, 7]
      [32256, 121856, 171360, 106080, 24310]
      (by decide +kernel) <;> omega
  omega

theorem case30u9 {p q a c d t r : ℕ}
    (h : (p,q,a,30,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^29) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<639 at ht
  have cut0 : d<355 ∨ 638<d := by
    by_contra! hblock
    apply light77 (j:=6) (k:=5) (v:=11) h hpmin hca (by decide) hh
      [67584, 18432, -2304, 512, -120, 24, -3]
      [67584, 322560, 612864, 578816, 271320, 50388]
      (by decide +kernel) <;> omega
  omega

theorem case30u11 {p q a c d t r : ℕ}
    (h : (p,q,a,30,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^29) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<769 at ht
  have cut0 : d<414 ∨ 768<d := by
    by_contra! hblock
    apply light77 (j:=7) (k:=6) (v:=13) h hpmin hca (by decide) hh
      [3514368, 946176, -118272, 26880, -6720, 1568, -294, 33]
      [3514368, 20275200, 48576000, 61824000, 44049600, 16640960, 2600150]
      (by decide +kernel) <;> omega
  omega

theorem case30u13 {p q a c d t r : ℕ}
    (h : (p,q,a,30,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^29) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<887 at ht
  have cut0 : d<473 ∨ 886<d := by
    by_contra! hblock
    apply light77 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [70287360, 18743296, -2342912, 540672, -140800, 35840, -8064, 1408, -143]
      [70287360, 475611136, 1375875072, 2204928000, 2113056000, 1210204800, 383231520, 51705840]
      (by decide +kernel) <;> omega
  omega

theorem case30u15 {p q a c d t r : ℕ}
    (h : (p,q,a,30,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^29) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1005 at ht
  have cut0 : d<532 ∨ 1004<d := by
    by_contra! hblock
    apply light77 (j:=9) (k:=8) (v:=17) h hpmin hca (by decide) hh
      [144834560, 38338560, -4792320, 1118208, -299520, 80640, -20160, 4320, -702, 65]
      [144834560, 1124597760, 3813089280, 7371972608, 8885859840, 6835276800, 3275236800, 893246400, 106073010]
      (by decide +kernel) <;> omega
  omega

theorem case36u3 {p q a c d t r : ℕ}
    (h : (p,q,a,36,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^35) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<309 at ht
  have cut0 : d<216 ∨ 308<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  omega

theorem case36u5 {p q a c d t r : ℕ}
    (h : (p,q,a,36,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^35) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<463 at ht
  have cut0 : d<216 ∨ 462<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, -48, 18, -5]
      [160, 352, 198]
      (by decide +kernel) <;> omega
  omega

theorem case36u7 {p q a c d t r : ℕ}
    (h : (p,q,a,36,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^35) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<605 at ht
  have cut0 : d<287 ∨ 604<d := by
    by_contra! hblock
    apply weighted75 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [896, -256, 96, -32, 7]
      [896, 2880, 3120, 1144]
      (by decide +kernel) <;> omega
  omega

theorem case36u9 {p q a c d t r : ℕ}
    (h : (p,q,a,36,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^35) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<747 at ht
  have cut0 : d<358 ∨ 746<d := by
    by_contra! hblock
    apply weighted75 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [32256, -8960, 3360, -1200, 350, -63]
      [32256, 136192, 217056, 155040, 41990]
      (by decide +kernel) <;> omega
  omega

theorem case36u11 {p q a c d t r : ℕ}
    (h : (p,q,a,36,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^35) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<901 at ht
  have cut0 : d<642 ∨ 900<d := by
    by_contra! hblock
    apply weighted75 (j:=9) (k:=8) (v:=17) h hpmin hca (by decide) hh
      [318636032, 421724160, 158146560, 12300288, -658944, 76032, -10560, 1440, -162, 11]
      [318636032, 2174222336, 6420750336, 10701250560, 10987891200, 7099868160, 2810364480, 620470080, 58169070]
      (by decide +kernel) <;> omega
  omega

theorem case36u13 {p q a c d t r : ℕ}
    (h : (p,q,a,36,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^35) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1043 at ht
  have cut0 : d<642 ∨ 1042<d := by
    by_contra! hblock
    apply weighted75 (j:=9) (k:=8) (v:=17) h hpmin hca (by decide) hh
      [1593180160, 1265172480, 158146560, -12300288, 1976832, -380160, 73920, -12960, 1782, -143]
      [1593180160, 11620843520, 36859863040, 66347753472, 74048832000, 52403788800, 22926657600, 5657227200, 601080390]
      (by decide +kernel) <;> omega
  omega

theorem case36u15 {p q a c d t r : ℕ}
    (h : (p,q,a,36,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^35) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1185 at ht
  have cut0 : d<642 ∨ 1184<d := by
    by_contra! hblock
    apply weighted75 (j:=9) (k:=8) (v:=17) h hpmin hca (by decide) hh
      [144834560, 38338560, -4792320, 1118208, -299520, 80640, -20160, 4320, -702, 65]
      [144834560, 1124597760, 3813089280, 7371972608, 8885859840, 6835276800, 3275236800, 893246400, 106073010]
      (by decide +kernel) <;> omega
  omega

end Stage77
