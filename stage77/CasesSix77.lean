import Cap77
import Fraction77
namespace Stage77
open Cubic850 Stage75 Stage76
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 8000

theorem case6u3 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : (2^a)^100≤p^405) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have hh5 : 2^a≤p^5 := by
    by_contra! hgt
    have H := Nat.pow_lt_pow_left hgt (by decide : (100:ℕ)≠0)
    rw [←pow_mul] at H
    exact H.not_ge (hh.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have ht := cap77 h hpmin hca hh5 (by decide)
  change d<117 at ht
  have cut0 : d<41 ∨ 72<d := by
    by_contra! hblock
    apply frac77 (j:=4) (k:=2) (v:=7) h hpmin hca (by decide) hh
      [1920, 640, -96, 24, -5]
      [1920, 3520, 1584]
      (by decide +kernel) <;> omega
  have cut1 : d<71 ∨ 92<d := by
    by_contra! hblock
    apply frac77 (j:=7) (k:=4) (v:=12) h hpmin hca (by decide) hh
      [135168, 215040, 96768, 8960, -560, 72, -10, 1]
      [135168, 417792, 470016, 226304, 38896]
      (by decide +kernel) <;> omega
  have cut2 : d<92 ∨ 100<d := by
    by_contra! hblock
    apply frac77 (j:=9) (k:=6) (v:=16) h hpmin hca (by decide) hh
      [46858240, 126517248, 126517248, 56770560, 10644480, 483840, -16128, 1152, -90, 5]
      [46858240, 196804608, 333864960, 291061760, 136435200, 32248320, 2956096]
      (by decide +kernel) <;> omega
  have cut3 : d<101 ∨ 112<d := by
    by_contra! hblock
    apply frac77 (j:=10) (k:=6) (v:=21) h hpmin hca (by decide) hh
      [299892736, 843448320, 885620736, 421724160, 85155840, 4257792, -161280, 13824, -1440, 140, -9]
      [299892736, 1293287424, 2263252992, 2047705088, 1004163072, 251040768, 24723712]
      (by decide +kernel) <;> omega
  have cut4 : d<113 ∨ 115<d := by
    by_contra! hblock
    apply frac77 (j:=11) (k:=7) (v:=23) h hpmin hca (by decide) hh
      [16684941312, 56079941632, 74223452160, 48709140480, 16236380160, 2435457024, 93671424, -2787840, 190080, -15840, 1232, -63]
      [16684941312, 81107353600, 164600217600, 180031488000, 114019942400, 41535836160, 7987660800, 618092800]
      (by decide +kernel) <;> omega
  omega

theorem case6u5 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : (2^a)^100≤p^437) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have hh5 : 2^a≤p^5 := by
    by_contra! hgt
    have H := Nat.pow_lt_pow_left hgt (by decide : (100:ℕ)≠0)
    rw [←pow_mul] at H
    exact H.not_ge (hh.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have ht := cap77 h hpmin hca hh5 (by decide)
  change d<139 at ht
  have cut0 : d<63 ∨ 99<d := by
    by_contra! hblock
    apply frac77 (j:=6) (k:=4) (v:=11) h hpmin hca (by decide) hh
      [215040, 193536, 26880, -2240, 360, -60, 7]
      [215040, 731136, 913920, 495040, 97240]
      (by decide +kernel) <;> omega
  have cut1 : d<94 ∨ 117<d := by
    by_contra! hblock
    apply frac77 (j:=9) (k:=6) (v:=16) h hpmin hca (by decide) hh
      [46858240, 98402304, 70287360, 18923520, 1182720, -53760, 5376, -640, 70, -5]
      [46858240, 215547904, 404152320, 393789440, 209200640, 57054720, 6180928]
      (by decide +kernel) <;> omega
  have cut2 : d<116 ∨ 124<d := by
    by_contra! hblock
    apply frac77 (j:=11) (k:=8) (v:=20) h hpmin hca (by decide) hh
      [4402970624, 14019985408, 17524981760, 10824253440, 3382579200, 473561088, 16912896, -464640, 29040, -2200, 154, -7]
      [4402970624, 25027411968, 60830515200, 82300108800, 67511808000, 34205982720, 10383959040, 1711641600, 115892400]
      (by decide +kernel) <;> omega
  have cut3 : d<125 ∨ 136<d := by
    by_contra! hblock
    apply frac77 (j:=12) (k:=8) (v:=23) h hpmin hca (by decide) hh
      [176118824960, 581192122368, 757079212032, 490699489280, 162363801600, 24354570240, 947122176, -28993536, 2090880, -193600, 18480, -1512, 77]
      [176118824960, 1021489184768, 2540282314752, 3528169881600, 2983378944000, 1566273945600, 495986749440, 86038517760, 6204700800]
      (by decide +kernel) <;> omega
  have cut4 : d<137 ∨ 138<d := by
    by_contra! hblock
    apply frac77 (j:=13) (k:=9) (v:=25) h hpmin hca (by decide) hh
      [4172661391360, 16026813071360, 25184991969280, 20777618374656, 9568640040960, 2392160010240, 281430589440, 8794705920, -219867648, 13087360, -1006720, 80080, -5460, 231]
      [4172661391360, 26458466549760, 73075764756480, 115094329491456, 113579930419200, 72564955545600, 29879687577600, 7603313356800, 1077136058880, 64115241600]
      (by decide +kernel) <;> omega
  omega

theorem case6u7 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : (2^a)^100≤p^460) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have hh5 : 2^a≤p^5 := by
    by_contra! hgt
    have H := Nat.pow_lt_pow_left hgt (by decide : (100:ℕ)≠0)
    rw [←pow_mul] at H
    exact H.not_ge (hh.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have ht := cap77 h hpmin hca hh5 (by decide)
  change d<161 at ht
  have cut0 : d<75 ∨ 122<d := by
    by_contra! hblock
    apply frac77 (j:=7) (k:=5) (v:=14) h hpmin hca (by decide) hh
      [540672, 473088, 64512, -5376, 896, -168, 28, -3]
      [540672, 2365440, 4085760, 3472896, 1447040, 235144]
      (by decide +kernel) <;> omega
  have cut1 : d<118 ∨ 143<d := by
    by_contra! hblock
    apply frac77 (j:=11) (k:=8) (v:=20) h hpmin hca (by decide) hh
      [4402970624, 11470897152, 11152261120, 4920115200, 922521600, 43051008, -1537536, 126720, -13200, 1400, -126, 7]
      [4402970624, 26881294336, 70563397632, 103769702400, 93230592000, 52209131520, 17713812480, 3309173760, 258529200]
      (by decide +kernel) <;> omega
  have cut2 : d<140 ∨ 148<d := by
    by_contra! hblock
    apply frac77 (j:=13) (k:=10) (v:=24) h hpmin hca (by decide) hh
      [872465563648, 3205362614272, 4808043921408, 3777748795392, 1652765097984, 391444365312, 43493818368, 1279229952, -29981952, 1665664, -118976, 8736, -546, 21]
      [872465563648, 6258992087040, 19843849912320, 36537882378240, 43160373559296, 34073979125760, 18141238886400, 6402790195200, 1425621254400, 179522676480, 9617286240]
      (by decide +kernel) <;> omega
  have cut3 : d<149 ∨ 160<d := by
    by_contra! hblock
    apply frac77 (j:=14) (k:=10) (v:=28) h hpmin hca (by decide) hh
      [5982621007872, 22684104654848, 35258988756992, 28848263528448, 13222120783872, 3305530195968, 391444365312, 12426805248, -319807488, 19987968, -1665664, 151424, -13104, 924, -39]
      [5982621007872, 43623278182400, 140827321958400, 264584665497600, 319706470809600, 258962241355776, 141974913024000, 51832111104000, 12005231616000, 1584023616000, 89761338240]
      (by decide +kernel) <;> omega
  omega

theorem case6u9 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : (2^a)^100≤p^476) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have hh5 : 2^a≤p^5 := by
    by_contra! hgt
    have H := Nat.pow_lt_pow_left hgt (by decide : (100:ℕ)≠0)
    rw [←pow_mul] at H
    exact H.not_ge (hh.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have ht := cap77 h hpmin hca hh5 (by decide)
  change d<183 at ht
  have cut0 : d<87 ∨ 146<d := by
    by_contra! hblock
    apply frac77 (j:=8) (k:=6) (v:=15) h hpmin hca (by decide) hh
      [98402304, 84344832, 11354112, -946176, 161280, -32256, 6272, -1008, 99]
      [98402304, 527155200, 1165824000, 1360128000, 880992000, 299537280, 41602400]
      (by decide +kernel) <;> omega
  have cut1 : d<141 ∨ 168<d := by
    by_contra! hblock
    apply frac77 (j:=13) (k:=10) (v:=24) h hpmin hca (by decide) hh
      [124637937664, 387461414912, 475520827392, 290596061184, 90811269120, 12904759296, 477954048, -14057472, 988416, -91520, 9152, -864, 66, -3]
      [124637937664, 948332134400, 3200620953600, 6299634892800, 7992661770240, 6814795825152, 3943747584000, 1524473856000, 375163488000, 52800787200, 3205762080]
      (by decide +kernel) <;> omega
  have cut2 : d<162 ∨ 182<d := by
    by_contra! hblock
    apply frac77 (j:=15) (k:=11) (v:=30) h hpmin hca (by decide) hh
      [39884140052480, 149565525196800, 230330908803072, 187143863402496, 85435241988096, 21358810497024, 2542715535360, 81730142208, -2150793216, 139403264, -12300288, 1223040, -122304, 11088, -792, 33]
      [39884140052480, 329044155432960, 1217463375101952, 2663201133035520, 3821114669137920, 3769008560013312, 2602410672390144, 1254733717045248, 412741354291200, 87898621747200, 10858065039360, 586088737920]
      (by decide +kernel) <;> omega
  omega

theorem case6u11 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : (2^a)^100≤p^421) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have hh5 : 2^a≤p^5 := by
    by_contra! hgt
    have H := Nat.pow_lt_pow_left hgt (by decide : (100:ℕ)≠0)
    rw [←pow_mul] at H
    exact H.not_ge (hh.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have ht := cap77 h hpmin hca hh5 (by decide)
  change d<205 at ht
  have cut0 : d<124 ∨ 199<d := by
    by_contra! hblock
    apply frac77 (j:=12) (k:=8) (v:=23) h hpmin hca (by decide) hh
      [105671294976, 158506942464, 68825382912, 6372720640, -421724160, 63258624, -12300288, 2635776, -570240, 116160, -20592, 2808, -221]
      [105671294976, 739699064832, 2248295841792, 3872065060864, 4128304660480, 2786605645824, 1161085685760, 272499701760, 27511989120]
      (by decide +kernel) <;> omega
  have cut1 : d<134 ∨ 203<d := by
    by_contra! hblock
    apply frac77 (j:=13) (k:=9) (v:=25) h hpmin hca (by decide) hh
      [119218896896, 246566354944, 176118824960, 48432676864, 3186360320, -159318016, 18743296, -2928640, 512512, -91520, 15488, -2288, 260, -17]
      [119218896896, 902270287872, 3007567626240, 5789567680512, 7084602556416, 5707040948224, 3021374619648, 1011620966400, 193894018560, 16157834880]
      (by decide +kernel) <;> omega
  omega

theorem case6u13 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^5) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<227 at ht
  have cut0 : d<133 ∨ 196<d := by
    by_contra! hblock
    apply light77 (j:=12) (k:=10) (v:=23) h hpmin hca (by decide) hh
      [387461414912, 739699064832, 484326768640, 121081692160, 7169310720, -318636032, 32800768, -4392960, 640640, -91520, 11616, -1144, 65]
      [387461414912, 3258198261760, 12218243481600, 26880135659520, 38374930513920, 37095766163456, 24548668784640, 10959227136000, 3150777801600, 525129633600, 38374857840]
      (by decide +kernel) <;> omega
  have cut1 : d<188 ∨ 216<d := by
    by_contra! hblock
    apply light77 (j:=17) (k:=14) (v:=32) h hpmin hca (by decide) hh
      [25310006052126720, 104097605536972800, 180435849597419520, 171102960825139200, 96245415464140800, 32438269656432640, 6238128780083200, 588166427836416, 15316834058240, -332974653440, 18162253824, -1375928320, 120393728, -10967040, 957440, -73216, 4290, -143]
      [25310006052126720, 268612644875796480, 1309486643769507840, 3883305219454402560, 7818618990955069440, 11293560764712878080, 12053704277722398720, 9642963422177918976, 5800845183653904384, 2606176821641609216, 858853725313712128, 200771000722685952, 31370468862919680, 2921136776709120, 121714032362880]
      (by decide +kernel) <;> omega
  have cut2 : d<210 ∨ 226<d := by
    by_contra! hblock
    apply light77 (j:=19) (k:=15) (v:=40) h hpmin hca (by decide) hh
      [3751209318041518080, 17818244260697210880, 36446408715062476800, 41951335031400038400, 29771915183574220800, 13397361832608399360, 3772820286194319360, 625595200516915200, 52132933376409600, 1225346724659200, -24506934493184, 1253195513856, -90811269120, 7779287040, -714424320, 65488896, -5601024, 411840, -22880, 715]
      [3751209318041518080, 42201104827967078400, 219317862969586483200, 697933407679256985600, 1519693710269349888000, 2396050416524674990080, 2822932961997461913600, 2527677218523237580800, 1731926983062218342400, 906671177030434816000, 359041786104052187136, 105400524329788047360, 22149385547564154880, 3136538862504714240, 266712488308224000, 10223978718481920]
      (by decide +kernel) <;> omega
  omega

theorem case6u15 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^5) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<249 at ht
  have cut0 : d<155 ∨ 232<d := by
    by_contra! hblock
    apply light77 (j:=14) (k:=11) (v:=28) h hpmin hca (by decide) hh
      [149565525196800, 293148429385728, 198485915729920, 51778934538240, 3236183408640, -154103971840, 17336696832, -2607022080, 443555840, -78274560, 13453440, -2119936, 283920, -28560, 1615]
      [149565525196800, 1414889868361728, 6042758812794880, 15369625676021760, 25848915909672960, 30157068561285120, 24879581563060224, 14497500534865920, 5839271048765440, 1545689395261440, 241513968009600, 16832791709760]
      (by decide +kernel) <;> omega
  have cut1 : d<210 ∨ 248<d := by
    by_contra! hblock
    apply light77 (j:=19) (k:=15) (v:=40) h hpmin hca (by decide) hh
      [63770558406705807360, 267273663910458163200, 473803313295812198400, 461464685345400422400, 267947236652167987200, 93781532828258795520, 18864101430971596800, 1876785601550745600, 52132933376409600, -1225346724659200, 73520803479552, -6265977569280, 635678883840, -70013583360, 7858667520, -851355648, 84015360, -7001280, 434720, -15015]
      [63770558406705807360, 745552851960751718400, 4032763153787702476800, 13379531921681075404800, 30427645176726316646400, 50205614541598422466560, 62035673140480809369600, 58395824971524027187200, 42174762479434019635200, 23340306585840621977600, 9802928766053061230592, 3063415239391581634560, 688158495805355294720, 104667463522842501120, 9612318078628392960, 400513253276183040]
      (by decide +kernel) <;> omega
  omega

end Stage77
