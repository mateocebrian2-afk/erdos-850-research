import Scope29_53
import NativeGroup174
import NativeGroup175
import NativeGroup176
import NativeGroup180
import NativeGroup181
import NativeGroup182
import NativeGroup183
import NativeGroup186
import NativeGroup187
import NativeGroup188
import NativeGroup189
import NativeGroup190
import NativeGroup191
import NativeGroup193
import NativeGroup194
import NativeGroup196
import NativeGroup198
import NativeGroup199
import NativeGroup200
import NativeGroup201
import NativeGroup202
import NativeGroup203
import NativeGroup205
import NativeGroup207
import NativeGroup208
import NativeGroup209
import NativeGroup210
import NativeGroup211
import NativeGroup212
import NativeGroup213
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def entries29Part2 : List SpecScopeEntry := [
  ⟨(7,41801760,720720,57),NativeGroup174.spec0,NativeGroup174.c0⟩,
  ⟨(5,41801760,720720,51),NativeGroup175.spec0,NativeGroup175.c0⟩,
  ⟨(7,41801760,720720,37),NativeGroup176.spec0,NativeGroup176.c0⟩,
  ⟨(7,41801760,1441440,22),NativeGroup180.spec0,NativeGroup180.c0⟩,
  ⟨(7,41801760,720720,31),NativeGroup181.spec0,NativeGroup181.c0⟩,
  ⟨(5,41801760,720720,47),NativeGroup182.spec0,NativeGroup182.c0⟩,
  ⟨(7,41801760,720720,1),NativeGroup183.spec0,NativeGroup183.c0⟩,
  ⟨(7,41801760,1441440,6),NativeGroup186.spec0,NativeGroup186.c0⟩,
  ⟨(7,41801760,1441440,1),NativeGroup187.spec0,NativeGroup187.c0⟩,
  ⟨(7,41801760,720720,47),NativeGroup188.spec0,NativeGroup188.c0⟩,
  ⟨(7,41801760,1441440,25),NativeGroup189.spec0,NativeGroup189.c0⟩,
  ⟨(5,41801760,720720,19),NativeGroup190.spec0,NativeGroup190.c0⟩,
  ⟨(7,41801760,1441440,3),NativeGroup191.spec0,NativeGroup191.c0⟩,
  ⟨(7,41801760,720720,19),NativeGroup193.spec0,NativeGroup193.c0⟩,
  ⟨(5,41801760,720720,9),NativeGroup194.spec0,NativeGroup194.c0⟩,
  ⟨(7,41801760,720720,21),NativeGroup196.spec0,NativeGroup196.c0⟩,
  ⟨(5,41801760,720720,17),NativeGroup198.spec0,NativeGroup198.c0⟩,
  ⟨(7,41801760,1441440,24),NativeGroup199.spec0,NativeGroup199.c0⟩,
  ⟨(5,41801760,1441440,0),NativeGroup200.spec0,NativeGroup200.c0⟩,
  ⟨(7,41801760,720720,13),NativeGroup201.spec0,NativeGroup201.c0⟩,
  ⟨(7,41801760,720720,53),NativeGroup202.spec0,NativeGroup202.c0⟩,
  ⟨(7,41801760,720720,11),NativeGroup203.spec0,NativeGroup203.c0⟩,
  ⟨(5,41801760,720720,35),NativeGroup205.spec0,NativeGroup205.c0⟩,
  ⟨(5,41801760,720720,41),NativeGroup207.spec0,NativeGroup207.c0⟩,
  ⟨(7,41801760,720720,5),NativeGroup208.spec0,NativeGroup208.c0⟩,
  ⟨(7,41801760,1441440,20),NativeGroup209.spec0,NativeGroup209.c0⟩,
  ⟨(7,41801760,720720,3),NativeGroup210.spec0,NativeGroup210.c0⟩,
  ⟨(5,41801760,720720,55),NativeGroup211.spec0,NativeGroup211.c0⟩,
  ⟨(7,41801760,720720,49),NativeGroup212.spec0,NativeGroup212.c0⟩,
  ⟨(5,41801760,720720,31),NativeGroup213.spec0,NativeGroup213.c0⟩]
theorem checkSpec174 : excludedFast (buildRaw NativeGroup174.spec0) 128 NativeGroup174.c0=true := NativeGroup174.check0
theorem checkSpec175 : excludedFast (buildRaw NativeGroup175.spec0) 128 NativeGroup175.c0=true := NativeGroup175.check0
theorem checkSpec176 : excludedFast (buildRaw NativeGroup176.spec0) 128 NativeGroup176.c0=true := NativeGroup176.check0
theorem checkSpec180 : excludedFast (buildRaw NativeGroup180.spec0) 128 NativeGroup180.c0=true := NativeGroup180.check0
theorem checkSpec181 : excludedFast (buildRaw NativeGroup181.spec0) 128 NativeGroup181.c0=true := NativeGroup181.check0
theorem checkSpec182 : excludedFast (buildRaw NativeGroup182.spec0) 128 NativeGroup182.c0=true := NativeGroup182.check0
theorem checkSpec183 : excludedFast (buildRaw NativeGroup183.spec0) 128 NativeGroup183.c0=true := NativeGroup183.check0
theorem checkSpec186 : excludedFast (buildRaw NativeGroup186.spec0) 128 NativeGroup186.c0=true := NativeGroup186.check0
theorem checkSpec187 : excludedFast (buildRaw NativeGroup187.spec0) 128 NativeGroup187.c0=true := NativeGroup187.check0
theorem checkSpec188 : excludedFast (buildRaw NativeGroup188.spec0) 128 NativeGroup188.c0=true := NativeGroup188.check0
theorem checkSpec189 : excludedFast (buildRaw NativeGroup189.spec0) 128 NativeGroup189.c0=true := NativeGroup189.check0
theorem checkSpec190 : excludedFast (buildRaw NativeGroup190.spec0) 128 NativeGroup190.c0=true := NativeGroup190.check0
theorem checkSpec191 : excludedFast (buildRaw NativeGroup191.spec0) 128 NativeGroup191.c0=true := NativeGroup191.check0
theorem checkSpec193 : excludedFast (buildRaw NativeGroup193.spec0) 128 NativeGroup193.c0=true := NativeGroup193.check0
theorem checkSpec194 : excludedFast (buildRaw NativeGroup194.spec0) 128 NativeGroup194.c0=true := NativeGroup194.check0
theorem checkSpec196 : excludedFast (buildRaw NativeGroup196.spec0) 128 NativeGroup196.c0=true := NativeGroup196.check0
theorem checkSpec198 : excludedFast (buildRaw NativeGroup198.spec0) 128 NativeGroup198.c0=true := NativeGroup198.check0
theorem checkSpec199 : excludedFast (buildRaw NativeGroup199.spec0) 128 NativeGroup199.c0=true := NativeGroup199.check0
theorem checkSpec200 : excludedFast (buildRaw NativeGroup200.spec0) 128 NativeGroup200.c0=true := NativeGroup200.check0
theorem checkSpec201 : excludedFast (buildRaw NativeGroup201.spec0) 128 NativeGroup201.c0=true := NativeGroup201.check0
theorem checkSpec202 : excludedFast (buildRaw NativeGroup202.spec0) 128 NativeGroup202.c0=true := NativeGroup202.check0
theorem checkSpec203 : excludedFast (buildRaw NativeGroup203.spec0) 128 NativeGroup203.c0=true := NativeGroup203.check0
theorem checkSpec205 : excludedFast (buildRaw NativeGroup205.spec0) 128 NativeGroup205.c0=true := NativeGroup205.check0
theorem checkSpec207 : excludedFast (buildRaw NativeGroup207.spec0) 128 NativeGroup207.c0=true := NativeGroup207.check0
theorem checkSpec208 : excludedFast (buildRaw NativeGroup208.spec0) 128 NativeGroup208.c0=true := NativeGroup208.check0
theorem checkSpec209 : excludedFast (buildRaw NativeGroup209.spec0) 128 NativeGroup209.c0=true := NativeGroup209.check0
theorem checkSpec210 : excludedFast (buildRaw NativeGroup210.spec0) 128 NativeGroup210.c0=true := NativeGroup210.check0
theorem checkSpec211 : excludedFast (buildRaw NativeGroup211.spec0) 128 NativeGroup211.c0=true := NativeGroup211.check0
theorem checkSpec212 : excludedFast (buildRaw NativeGroup212.spec0) 128 NativeGroup212.c0=true := NativeGroup212.check0
theorem checkSpec213 : excludedFast (buildRaw NativeGroup213.spec0) 128 NativeGroup213.c0=true := NativeGroup213.check0
theorem checks29Part2 : entries29Part2.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true := by
  simp only [entries29Part2,List.all_cons,List.all_nil,
    checkSpec174,
    checkSpec175,
    checkSpec176,
    checkSpec180,
    checkSpec181,
    checkSpec182,
    checkSpec183,
    checkSpec186,
    checkSpec187,
    checkSpec188,
    checkSpec189,
    checkSpec190,
    checkSpec191,
    checkSpec193,
    checkSpec194,
    checkSpec196,
    checkSpec198,
    checkSpec199,
    checkSpec200,
    checkSpec201,
    checkSpec202,
    checkSpec203,
    checkSpec205,
    checkSpec207,
    checkSpec208,
    checkSpec209,
    checkSpec210,
    checkSpec211,
    checkSpec212,
    checkSpec213,Bool.and_self]
end Stage53
#print axioms Stage53.checks29Part2
