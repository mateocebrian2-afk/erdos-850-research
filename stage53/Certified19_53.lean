import Scope53
import NativeGroup070
import NativeGroup077
import NativeGroup080
import NativeGroup082
import NativeGroup097
import NativeGroup111
import NativeGroup114
import NativeGroup116
import NativeGroup119
import NativeGroup124
import NativeGroup126
import NativeGroup127
import NativeGroup131
import NativeGroup134
import NativeGroup136
import NativeGroup139
import NativeGroup141
import NativeGroup142
import NativeGroup155
import NativeGroup162
import NativeGroup165
import NativeGroup172
import NativeGroup192
import NativeGroup224
import NativeGroup228
import NativeGroup230
import NativeGroup232
import NativeGroup233
import NativeGroup254
import NativeGroup255
import NativeGroup256
import NativeGroup257
import NativeGroup258
import NativeGroup259
import NativeGroup260
import NativeGroup261
import NativeGroup262
import NativeGroup263
import NativeGroup264
import NativeGroup266
import NativeGroup267
import NativeGroup268
import NativeGroup270
import NativeGroup271
import NativeGroup273
import NativeGroup274
import NativeGroup277
import NativeGroup278
import NativeGroup279
import NativeGroup281
import NativeGroup283
import NativeGroup284
import NativeGroup285
import NativeGroup286
import NativeGroup288
import NativeGroup289
import NativeGroup290
import NativeGroup291
import NativeGroup292
import NativeGroup293
import NativeGroup294
import NativeGroup295
import NativeGroup296
import NativeGroup297
import NativeGroup299
import NativeGroup300
import NativeGroup301
import NativeGroup302
import NativeGroup303
import NativeGroup304
import NativeGroup305
import NativeGroup306
import NativeGroup308
import NativeGroup310
import NativeGroup311
import NativeGroup312
import NativeGroup316
import NativeGroup317
import NativeGroup318
import NativeGroup322
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def entries19 : List ScopeEntry := [
  ⟨(5,54774720,2882880,16),NativeGroup070.raw0,NativeGroup070.c0⟩,
  ⟨(7,54774720,2882880,11),NativeGroup077.raw0,NativeGroup077.c0⟩,
  ⟨(7,54774720,2882880,10),NativeGroup080.raw0,NativeGroup080.c0⟩,
  ⟨(7,54774720,2882880,8),NativeGroup082.raw0,NativeGroup082.c0⟩,
  ⟨(5,27387360,1441440,0),NativeGroup097.raw0,NativeGroup097.c0⟩,
  ⟨(5,27387360,1441440,13),NativeGroup111.raw0,NativeGroup111.c0⟩,
  ⟨(5,27387360,1441440,12),NativeGroup114.raw0,NativeGroup114.c0⟩,
  ⟨(5,27387360,1441440,17),NativeGroup116.raw0,NativeGroup116.c0⟩,
  ⟨(5,27387360,1441440,14),NativeGroup119.raw0,NativeGroup119.c0⟩,
  ⟨(5,27387360,1441440,5),NativeGroup124.raw0,NativeGroup124.c0⟩,
  ⟨(5,27387360,1441440,6),NativeGroup126.raw0,NativeGroup126.c0⟩,
  ⟨(5,27387360,1441440,11),NativeGroup127.raw0,NativeGroup127.c0⟩,
  ⟨(5,27387360,1441440,3),NativeGroup131.raw0,NativeGroup131.c0⟩,
  ⟨(5,27387360,1441440,9),NativeGroup134.raw0,NativeGroup134.c0⟩,
  ⟨(5,27387360,1441440,4),NativeGroup136.raw0,NativeGroup136.c0⟩,
  ⟨(5,27387360,1441440,16),NativeGroup139.raw0,NativeGroup139.c0⟩,
  ⟨(5,27387360,1441440,18),NativeGroup141.raw0,NativeGroup141.c0⟩,
  ⟨(5,27387360,1441440,15),NativeGroup142.raw0,NativeGroup142.c0⟩,
  ⟨(5,27387360,1441440,7),NativeGroup155.raw0,NativeGroup155.c0⟩,
  ⟨(5,27387360,1441440,10),NativeGroup162.raw0,NativeGroup162.c0⟩,
  ⟨(5,27387360,1441440,2),NativeGroup165.raw0,NativeGroup165.c0⟩,
  ⟨(5,27387360,1441440,1),NativeGroup172.raw0,NativeGroup172.c0⟩,
  ⟨(7,27387360,1441440,9),NativeGroup192.raw0,NativeGroup192.c0⟩,
  ⟨(7,27387360,1441440,1),NativeGroup224.raw0,NativeGroup224.c0⟩,
  ⟨(7,27387360,1441440,18),NativeGroup228.raw0,NativeGroup228.c0⟩,
  ⟨(7,27387360,1441440,8),NativeGroup230.raw0,NativeGroup230.c0⟩,
  ⟨(5,27387360,720720,19),NativeGroup232.raw0,NativeGroup232.c0⟩,
  ⟨(7,27387360,720720,33),NativeGroup233.raw0,NativeGroup233.c0⟩,
  ⟨(7,27387360,1441440,12),NativeGroup254.raw0,NativeGroup254.c0⟩,
  ⟨(7,27387360,1441440,14),NativeGroup255.raw0,NativeGroup255.c0⟩,
  ⟨(7,27387360,1441440,10),NativeGroup256.raw0,NativeGroup256.c0⟩,
  ⟨(7,27387360,1441440,7),NativeGroup257.raw0,NativeGroup257.c0⟩,
  ⟨(7,27387360,720720,17),NativeGroup258.raw0,NativeGroup258.c0⟩,
  ⟨(7,27387360,1441440,13),NativeGroup259.raw0,NativeGroup259.c0⟩,
  ⟨(5,27387360,720720,25),NativeGroup260.raw0,NativeGroup260.c0⟩,
  ⟨(5,27387360,720720,35),NativeGroup261.raw0,NativeGroup261.c0⟩,
  ⟨(7,27387360,1441440,17),NativeGroup262.raw0,NativeGroup262.c0⟩,
  ⟨(7,27387360,1441440,11),NativeGroup263.raw0,NativeGroup263.c0⟩,
  ⟨(7,27387360,1441440,2),NativeGroup264.raw0,NativeGroup264.c0⟩,
  ⟨(7,27387360,720720,29),NativeGroup266.raw0,NativeGroup266.c0⟩,
  ⟨(5,27387360,720720,7),NativeGroup267.raw0,NativeGroup267.c0⟩,
  ⟨(7,27387360,720720,9),NativeGroup268.raw0,NativeGroup268.c0⟩,
  ⟨(7,27387360,1441440,16),NativeGroup270.raw0,NativeGroup270.c0⟩,
  ⟨(7,27387360,1441440,6),NativeGroup271.raw0,NativeGroup271.c0⟩,
  ⟨(5,27387360,720720,17),NativeGroup273.raw0,NativeGroup273.c0⟩,
  ⟨(7,27387360,720720,23),NativeGroup274.raw0,NativeGroup274.c0⟩,
  ⟨(5,27387360,720720,11),NativeGroup277.raw0,NativeGroup277.c0⟩,
  ⟨(7,27387360,720720,31),NativeGroup278.raw0,NativeGroup278.c0⟩,
  ⟨(7,27387360,1441440,3),NativeGroup279.raw0,NativeGroup279.c0⟩,
  ⟨(7,27387360,1441440,0),NativeGroup281.raw0,NativeGroup281.c0⟩,
  ⟨(5,27387360,720720,31),NativeGroup283.raw0,NativeGroup283.c0⟩,
  ⟨(5,27387360,720720,33),NativeGroup284.raw0,NativeGroup284.c0⟩,
  ⟨(5,27387360,720720,37),NativeGroup285.raw0,NativeGroup285.c0⟩,
  ⟨(7,27387360,720720,13),NativeGroup286.raw0,NativeGroup286.c0⟩,
  ⟨(5,27387360,720720,27),NativeGroup288.raw0,NativeGroup288.c0⟩,
  ⟨(5,27387360,720720,29),NativeGroup289.raw0,NativeGroup289.c0⟩,
  ⟨(7,27387360,720720,25),NativeGroup290.raw0,NativeGroup290.c0⟩,
  ⟨(5,27387360,720720,3),NativeGroup291.raw0,NativeGroup291.c0⟩,
  ⟨(5,27387360,720720,15),NativeGroup292.raw0,NativeGroup292.c0⟩,
  ⟨(5,27387360,720720,9),NativeGroup293.raw0,NativeGroup293.c0⟩,
  ⟨(7,27387360,720720,15),NativeGroup294.raw0,NativeGroup294.c0⟩,
  ⟨(5,27387360,720720,21),NativeGroup295.raw0,NativeGroup295.c0⟩,
  ⟨(7,27387360,720720,5),NativeGroup296.raw0,NativeGroup296.c0⟩,
  ⟨(7,27387360,720720,27),NativeGroup297.raw0,NativeGroup297.c0⟩,
  ⟨(7,27387360,720720,35),NativeGroup299.raw0,NativeGroup299.c0⟩,
  ⟨(5,27387360,720720,23),NativeGroup300.raw0,NativeGroup300.c0⟩,
  ⟨(7,27387360,720720,1),NativeGroup301.raw0,NativeGroup301.c0⟩,
  ⟨(7,27387360,720720,11),NativeGroup302.raw0,NativeGroup302.c0⟩,
  ⟨(7,27387360,720720,7),NativeGroup303.raw0,NativeGroup303.c0⟩,
  ⟨(5,27387360,720720,13),NativeGroup304.raw0,NativeGroup304.c0⟩,
  ⟨(7,27387360,720720,3),NativeGroup305.raw0,NativeGroup305.c0⟩,
  ⟨(7,27387360,720720,37),NativeGroup306.raw0,NativeGroup306.c0⟩,
  ⟨(7,27387360,720720,21),NativeGroup308.raw0,NativeGroup308.c0⟩,
  ⟨(5,27387360,720720,5),NativeGroup310.raw0,NativeGroup310.c0⟩,
  ⟨(7,27387360,720720,19),NativeGroup311.raw0,NativeGroup311.c0⟩,
  ⟨(5,27387360,720720,1),NativeGroup312.raw0,NativeGroup312.c0⟩,
  ⟨(5,82162080,4324320,5),NativeGroup316.raw0,NativeGroup316.c0⟩,
  ⟨(7,82162080,4324320,7),NativeGroup317.raw0,NativeGroup317.c0⟩,
  ⟨(7,82162080,4324320,15),NativeGroup318.raw0,NativeGroup318.c0⟩,
  ⟨(7,54774720,1441440,23),NativeGroup322.raw0,NativeGroup322.c0⟩]
theorem allChecks19 : entries19.all (fun e => excludedFast e.plan 128 e.c)=true := by
  simp only [entries19,List.all_cons,List.all_nil,
    NativeGroup070.check0,
    NativeGroup077.check0,
    NativeGroup080.check0,
    NativeGroup082.check0,
    NativeGroup097.check0,
    NativeGroup111.check0,
    NativeGroup114.check0,
    NativeGroup116.check0,
    NativeGroup119.check0,
    NativeGroup124.check0,
    NativeGroup126.check0,
    NativeGroup127.check0,
    NativeGroup131.check0,
    NativeGroup134.check0,
    NativeGroup136.check0,
    NativeGroup139.check0,
    NativeGroup141.check0,
    NativeGroup142.check0,
    NativeGroup155.check0,
    NativeGroup162.check0,
    NativeGroup165.check0,
    NativeGroup172.check0,
    NativeGroup192.check0,
    NativeGroup224.check0,
    NativeGroup228.check0,
    NativeGroup230.check0,
    NativeGroup232.check0,
    NativeGroup233.check0,
    NativeGroup254.check0,
    NativeGroup255.check0,
    NativeGroup256.check0,
    NativeGroup257.check0,
    NativeGroup258.check0,
    NativeGroup259.check0,
    NativeGroup260.check0,
    NativeGroup261.check0,
    NativeGroup262.check0,
    NativeGroup263.check0,
    NativeGroup264.check0,
    NativeGroup266.check0,
    NativeGroup267.check0,
    NativeGroup268.check0,
    NativeGroup270.check0,
    NativeGroup271.check0,
    NativeGroup273.check0,
    NativeGroup274.check0,
    NativeGroup277.check0,
    NativeGroup278.check0,
    NativeGroup279.check0,
    NativeGroup281.check0,
    NativeGroup283.check0,
    NativeGroup284.check0,
    NativeGroup285.check0,
    NativeGroup286.check0,
    NativeGroup288.check0,
    NativeGroup289.check0,
    NativeGroup290.check0,
    NativeGroup291.check0,
    NativeGroup292.check0,
    NativeGroup293.check0,
    NativeGroup294.check0,
    NativeGroup295.check0,
    NativeGroup296.check0,
    NativeGroup297.check0,
    NativeGroup299.check0,
    NativeGroup300.check0,
    NativeGroup301.check0,
    NativeGroup302.check0,
    NativeGroup303.check0,
    NativeGroup304.check0,
    NativeGroup305.check0,
    NativeGroup306.check0,
    NativeGroup308.check0,
    NativeGroup310.check0,
    NativeGroup311.check0,
    NativeGroup312.check0,
    NativeGroup316.check0,
    NativeGroup317.check0,
    NativeGroup318.check0,
    NativeGroup322.check0,Bool.and_self]
theorem coverage19 : (rejected (Stage50.projRows Stage50.roots12 19 Stage50.f19)).all (fun q => (scopedOriginals entries19).contains q)=true := by native_decide
theorem period19FromCertificates (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈entries19, good e.label → localCompatible e) :
    Stage50.ProjRejects good Stage50.roots12 19 Stage50.f19 :=
  scopedProjection entries19 Stage50.roots12 19 Stage50.f19 allChecks19 coverage19 good hproj hlocal
end Stage53
#print axioms Stage53.allChecks19
#print axioms Stage53.coverage19
#print axioms Stage53.period19FromCertificates
