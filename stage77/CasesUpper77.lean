import Cap77
namespace Stage77
open Cubic850 Stage75 Stage76
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 8000

theorem case42u3 {p q a c d t r : ℕ}
    (h : (p,q,a,42,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^41) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<345 at ht
  have cut0 : d<252 ∨ 344<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  omega

theorem case42u5 {p q a c d t r : ℕ}
    (h : (p,q,a,42,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^41) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<523 at ht
  have cut0 : d<252 ∨ 522<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, -48, 18, -5]
      [160, 352, 198]
      (by decide +kernel) <;> omega
  omega

theorem case42u7 {p q a c d t r : ℕ}
    (h : (p,q,a,42,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^41) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<689 at ht
  have cut0 : d<335 ∨ 688<d := by
    by_contra! hblock
    apply weighted75 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [896, -256, 96, -32, 7]
      [896, 2880, 3120, 1144]
      (by decide +kernel) <;> omega
  omega

theorem case42u9 {p q a c d t r : ℕ}
    (h : (p,q,a,42,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^41) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<867 at ht
  have cut0 : d<418 ∨ 866<d := by
    by_contra! hblock
    apply weighted75 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [32256, -8960, 3360, -1200, 350, -63]
      [32256, 136192, 217056, 155040, 41990]
      (by decide +kernel) <;> omega
  omega

theorem case42u11 {p q a c d t r : ℕ}
    (h : (p,q,a,42,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^41) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1033 at ht
  have cut0 : d<501 ∨ 1032<d := by
    by_contra! hblock
    apply weighted75 (j:=6) (k:=5) (v:=11) h hpmin hca (by decide) hh
      [67584, -18432, 6912, -2560, 840, -216, 33]
      [67584, 353280, 741888, 783104, 416024, 89148]
      (by decide +kernel) <;> omega
  omega

theorem case42u13 {p q a c d t r : ℕ}
    (h : (p,q,a,42,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^41) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1199 at ht
  have cut0 : d<584 ∨ 1198<d := by
    by_contra! hblock
    apply weighted75 (j:=7) (k:=6) (v:=13) h hpmin hca (by decide) hh
      [1171456, -315392, 118272, -44800, 15680, -4704, 1078, -143]
      [1171456, 7299072, 19008000, 26496000, 20865600, 8809920, 1560090]
      (by decide +kernel) <;> omega
  omega

theorem case42u15 {p q a c d t r : ℕ}
    (h : (p,q,a,42,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^41) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1389 at ht
  have cut0 : d<999 ∨ 1388<d := by
    by_contra! hblock
    apply weighted75 (j:=12) (k:=11) (v:=23) h hpmin hca (by decide) hh
      [62318968832, 113799856128, 71124910080, 16934502400, 952565760, -40108032, 3899392, -491520, 67200, -8960, 1056, -96, 5]
      [62318968832, 581192122368, 2443648696320, 6109121740800, 10080050872320, 11512479154176, 9273941540864, 5260429025280, 2054855088000, 525129633600, 78769445040, 5232935160]
      (by decide +kernel) <;> omega
  omega

theorem case48u3 {p q a c d t r : ℕ}
    (h : (p,q,a,48,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^47) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<381 at ht
  have cut0 : d<288 ∨ 380<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  omega

theorem case48u5 {p q a c d t r : ℕ}
    (h : (p,q,a,48,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^47) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<583 at ht
  have cut0 : d<288 ∨ 582<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, -48, 18, -5]
      [160, 352, 198]
      (by decide +kernel) <;> omega
  omega

theorem case48u7 {p q a c d t r : ℕ}
    (h : (p,q,a,48,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^47) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<785 at ht
  have cut0 : d<383 ∨ 784<d := by
    by_contra! hblock
    apply weighted75 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [896, -256, 96, -32, 7]
      [896, 2880, 3120, 1144]
      (by decide +kernel) <;> omega
  omega

theorem case48u9 {p q a c d t r : ℕ}
    (h : (p,q,a,48,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^47) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<975 at ht
  have cut0 : d<478 ∨ 974<d := by
    by_contra! hblock
    apply weighted75 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [32256, -8960, 3360, -1200, 350, -63]
      [32256, 136192, 217056, 155040, 41990]
      (by decide +kernel) <;> omega
  omega

theorem case48u11 {p q a c d t r : ℕ}
    (h : (p,q,a,48,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^47) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1165 at ht
  have cut0 : d<573 ∨ 1164<d := by
    by_contra! hblock
    apply weighted75 (j:=6) (k:=5) (v:=11) h hpmin hca (by decide) hh
      [67584, -18432, 6912, -2560, 840, -216, 33]
      [67584, 353280, 741888, 783104, 416024, 89148]
      (by decide +kernel) <;> omega
  omega

theorem case48u13 {p q a c d t r : ℕ}
    (h : (p,q,a,48,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^47) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1379 at ht
  have cut0 : d<668 ∨ 1378<d := by
    by_contra! hblock
    apply weighted75 (j:=7) (k:=6) (v:=13) h hpmin hca (by decide) hh
      [1171456, -315392, 118272, -44800, 15680, -4704, 1078, -143]
      [1171456, 7299072, 19008000, 26496000, 20865600, 8809920, 1560090]
      (by decide +kernel) <;> omega
  omega

theorem case48u15 {p q a c d t r : ℕ}
    (h : (p,q,a,48,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^47) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1569 at ht
  have cut0 : d<763 ∨ 1568<d := by
    by_contra! hblock
    apply weighted75 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [70287360, -18743296, 7028736, -2703360, 985600, -322560, 88704, -18304, 2145]
      [70287360, 508411904, 1579708416, 2734110720, 2848032000, 1786492800, 625272480, 94287120]
      (by decide +kernel) <;> omega
  omega

theorem case54u3 {p q a c d t r : ℕ}
    (h : (p,q,a,54,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^53) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<429 at ht
  have cut0 : d<324 ∨ 428<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  omega

theorem case54u5 {p q a c d t r : ℕ}
    (h : (p,q,a,54,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^53) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<643 at ht
  have cut0 : d<324 ∨ 642<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, -48, 18, -5]
      [160, 352, 198]
      (by decide +kernel) <;> omega
  omega

theorem case54u7 {p q a c d t r : ℕ}
    (h : (p,q,a,54,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^53) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<869 at ht
  have cut0 : d<431 ∨ 868<d := by
    by_contra! hblock
    apply weighted75 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [896, -256, 96, -32, 7]
      [896, 2880, 3120, 1144]
      (by decide +kernel) <;> omega
  omega

theorem case54u9 {p q a c d t r : ℕ}
    (h : (p,q,a,54,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^53) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1083 at ht
  have cut0 : d<538 ∨ 1082<d := by
    by_contra! hblock
    apply weighted75 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [32256, -8960, 3360, -1200, 350, -63]
      [32256, 136192, 217056, 155040, 41990]
      (by decide +kernel) <;> omega
  omega

theorem case54u11 {p q a c d t r : ℕ}
    (h : (p,q,a,54,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^53) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1321 at ht
  have cut0 : d<645 ∨ 1320<d := by
    by_contra! hblock
    apply weighted75 (j:=6) (k:=5) (v:=11) h hpmin hca (by decide) hh
      [67584, -18432, 6912, -2560, 840, -216, 33]
      [67584, 353280, 741888, 783104, 416024, 89148]
      (by decide +kernel) <;> omega
  omega

theorem case54u13 {p q a c d t r : ℕ}
    (h : (p,q,a,54,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^53) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1535 at ht
  have cut0 : d<752 ∨ 1534<d := by
    by_contra! hblock
    apply weighted75 (j:=7) (k:=6) (v:=13) h hpmin hca (by decide) hh
      [1171456, -315392, 118272, -44800, 15680, -4704, 1078, -143]
      [1171456, 7299072, 19008000, 26496000, 20865600, 8809920, 1560090]
      (by decide +kernel) <;> omega
  omega

theorem case54u15 {p q a c d t r : ℕ}
    (h : (p,q,a,54,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^53) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1749 at ht
  have cut0 : d<859 ∨ 1748<d := by
    by_contra! hblock
    apply weighted75 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [70287360, -18743296, 7028736, -2703360, 985600, -322560, 88704, -18304, 2145]
      [70287360, 508411904, 1579708416, 2734110720, 2848032000, 1786492800, 625272480, 94287120]
      (by decide +kernel) <;> omega
  omega

theorem case60u3 {p q a c d t r : ℕ}
    (h : (p,q,a,60,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^59) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<465 at ht
  have cut0 : d<360 ∨ 464<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  omega

theorem case60u5 {p q a c d t r : ℕ}
    (h : (p,q,a,60,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^59) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<703 at ht
  have cut0 : d<360 ∨ 702<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, -48, 18, -5]
      [160, 352, 198]
      (by decide +kernel) <;> omega
  omega

theorem case60u7 {p q a c d t r : ℕ}
    (h : (p,q,a,60,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^59) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<953 at ht
  have cut0 : d<479 ∨ 952<d := by
    by_contra! hblock
    apply weighted75 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [896, -256, 96, -32, 7]
      [896, 2880, 3120, 1144]
      (by decide +kernel) <;> omega
  omega

theorem case60u9 {p q a c d t r : ℕ}
    (h : (p,q,a,60,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^59) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1191 at ht
  have cut0 : d<598 ∨ 1190<d := by
    by_contra! hblock
    apply weighted75 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [32256, -8960, 3360, -1200, 350, -63]
      [32256, 136192, 217056, 155040, 41990]
      (by decide +kernel) <;> omega
  omega

theorem case60u11 {p q a c d t r : ℕ}
    (h : (p,q,a,60,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^59) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1453 at ht
  have cut0 : d<717 ∨ 1452<d := by
    by_contra! hblock
    apply weighted75 (j:=6) (k:=5) (v:=11) h hpmin hca (by decide) hh
      [67584, -18432, 6912, -2560, 840, -216, 33]
      [67584, 353280, 741888, 783104, 416024, 89148]
      (by decide +kernel) <;> omega
  omega

theorem case60u13 {p q a c d t r : ℕ}
    (h : (p,q,a,60,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^59) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1691 at ht
  have cut0 : d<836 ∨ 1690<d := by
    by_contra! hblock
    apply weighted75 (j:=7) (k:=6) (v:=13) h hpmin hca (by decide) hh
      [1171456, -315392, 118272, -44800, 15680, -4704, 1078, -143]
      [1171456, 7299072, 19008000, 26496000, 20865600, 8809920, 1560090]
      (by decide +kernel) <;> omega
  omega

theorem case60u15 {p q a c d t r : ℕ}
    (h : (p,q,a,60,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^59) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1929 at ht
  have cut0 : d<955 ∨ 1928<d := by
    by_contra! hblock
    apply weighted75 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [70287360, -18743296, 7028736, -2703360, 985600, -322560, 88704, -18304, 2145]
      [70287360, 508411904, 1579708416, 2734110720, 2848032000, 1786492800, 625272480, 94287120]
      (by decide +kernel) <;> omega
  omega

theorem case66u3 {p q a c d t r : ℕ}
    (h : (p,q,a,66,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^65) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<501 at ht
  have cut0 : d<396 ∨ 500<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, 48, -6, 1]
      [160, 288, 126]
      (by decide +kernel) <;> omega
  omega

theorem case66u5 {p q a c d t r : ℕ}
    (h : (p,q,a,66,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^65) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<775 at ht
  have cut0 : d<396 ∨ 774<d := by
    by_contra! hblock
    apply weighted75 (j:=3) (k:=2) (v:=5) h hpmin hca (by decide) hh
      [160, -48, 18, -5]
      [160, 352, 198]
      (by decide +kernel) <;> omega
  omega

theorem case66u7 {p q a c d t r : ℕ}
    (h : (p,q,a,66,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^65) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1037 at ht
  have cut0 : d<527 ∨ 1036<d := by
    by_contra! hblock
    apply weighted75 (j:=4) (k:=3) (v:=7) h hpmin hca (by decide) hh
      [896, -256, 96, -32, 7]
      [896, 2880, 3120, 1144]
      (by decide +kernel) <;> omega
  omega

theorem case66u9 {p q a c d t r : ℕ}
    (h : (p,q,a,66,c,d,t,9,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^65) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1323 at ht
  have cut0 : d<658 ∨ 1322<d := by
    by_contra! hblock
    apply weighted75 (j:=5) (k:=4) (v:=9) h hpmin hca (by decide) hh
      [32256, -8960, 3360, -1200, 350, -63]
      [32256, 136192, 217056, 155040, 41990]
      (by decide +kernel) <;> omega
  omega

theorem case66u11 {p q a c d t r : ℕ}
    (h : (p,q,a,66,c,d,t,11,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^65) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1585 at ht
  have cut0 : d<789 ∨ 1584<d := by
    by_contra! hblock
    apply weighted75 (j:=6) (k:=5) (v:=11) h hpmin hca (by decide) hh
      [67584, -18432, 6912, -2560, 840, -216, 33]
      [67584, 353280, 741888, 783104, 416024, 89148]
      (by decide +kernel) <;> omega
  omega

theorem case66u13 {p q a c d t r : ℕ}
    (h : (p,q,a,66,c,d,t,13,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^65) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<1847 at ht
  have cut0 : d<920 ∨ 1846<d := by
    by_contra! hblock
    apply weighted75 (j:=7) (k:=6) (v:=13) h hpmin hca (by decide) hh
      [1171456, -315392, 118272, -44800, 15680, -4704, 1078, -143]
      [1171456, 7299072, 19008000, 26496000, 20865600, 8809920, 1560090]
      (by decide +kernel) <;> omega
  omega

theorem case66u15 {p q a c d t r : ℕ}
    (h : (p,q,a,66,c,d,t,15,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^65) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1
  have ht := cap77 h hpmin hca hh (by decide)
  change d<2109 at ht
  have cut0 : d<1051 ∨ 2108<d := by
    by_contra! hblock
    apply weighted75 (j:=8) (k:=7) (v:=15) h hpmin hca (by decide) hh
      [70287360, -18743296, 7028736, -2703360, 985600, -322560, 88704, -18304, 2145]
      [70287360, 508411904, 1579708416, 2734110720, 2848032000, 1786492800, 625272480, 94287120]
      (by decide +kernel) <;> omega
  omega

end Stage77
