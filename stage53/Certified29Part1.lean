import Scope29_53
import NativeGroup128
import NativeGroup129
import NativeGroup130
import NativeGroup132
import NativeGroup133
import NativeGroup135
import NativeGroup137
import NativeGroup138
import NativeGroup140
import NativeGroup143
import NativeGroup144
import NativeGroup145
import NativeGroup146
import NativeGroup147
import NativeGroup148
import NativeGroup149
import NativeGroup152
import NativeGroup153
import NativeGroup154
import NativeGroup156
import NativeGroup157
import NativeGroup158
import NativeGroup160
import NativeGroup161
import NativeGroup163
import NativeGroup166
import NativeGroup167
import NativeGroup169
import NativeGroup171
import NativeGroup173
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def entries29Part1 : List SpecScopeEntry := [
  ⟨(7,41801760,1441440,19),NativeGroup128.spec0,NativeGroup128.c0⟩,
  ⟨(5,41801760,720720,53),NativeGroup129.spec0,NativeGroup129.c0⟩,
  ⟨(5,41801760,1441440,21),NativeGroup130.spec0,NativeGroup130.c0⟩,
  ⟨(7,41801760,1441440,27),NativeGroup132.spec0,NativeGroup132.c0⟩,
  ⟨(5,41801760,720720,43),NativeGroup133.spec0,NativeGroup133.c0⟩,
  ⟨(7,41801760,1441440,18),NativeGroup135.spec0,NativeGroup135.c0⟩,
  ⟨(5,41801760,720720,15),NativeGroup137.spec0,NativeGroup137.c0⟩,
  ⟨(7,41801760,1441440,2),NativeGroup138.spec0,NativeGroup138.c0⟩,
  ⟨(7,41801760,1441440,16),NativeGroup140.spec0,NativeGroup140.c0⟩,
  ⟨(5,41801760,720720,33),NativeGroup143.spec0,NativeGroup143.c0⟩,
  ⟨(7,41801760,1441440,26),NativeGroup144.spec0,NativeGroup144.c0⟩,
  ⟨(7,41801760,1441440,23),NativeGroup145.spec0,NativeGroup145.c0⟩,
  ⟨(7,41801760,1441440,11),NativeGroup146.spec0,NativeGroup146.c0⟩,
  ⟨(5,41801760,720720,5),NativeGroup147.spec0,NativeGroup147.c0⟩,
  ⟨(5,41801760,720720,1),NativeGroup148.spec0,NativeGroup148.c0⟩,
  ⟨(7,41801760,1441440,7),NativeGroup149.spec0,NativeGroup149.c0⟩,
  ⟨(7,41801760,1441440,4),NativeGroup152.spec0,NativeGroup152.c0⟩,
  ⟨(7,41801760,720720,55),NativeGroup153.spec0,NativeGroup153.c0⟩,
  ⟨(5,41801760,720720,3),NativeGroup154.spec0,NativeGroup154.c0⟩,
  ⟨(5,41801760,720720,23),NativeGroup156.spec0,NativeGroup156.c0⟩,
  ⟨(5,41801760,720720,13),NativeGroup157.spec0,NativeGroup157.c0⟩,
  ⟨(5,41801760,720720,49),NativeGroup158.spec0,NativeGroup158.c0⟩,
  ⟨(7,41801760,720720,33),NativeGroup160.spec0,NativeGroup160.c0⟩,
  ⟨(7,41801760,1441440,10),NativeGroup161.spec0,NativeGroup161.c0⟩,
  ⟨(7,41801760,1441440,13),NativeGroup163.spec0,NativeGroup163.c0⟩,
  ⟨(7,41801760,720720,9),NativeGroup166.spec0,NativeGroup166.c0⟩,
  ⟨(7,41801760,1441440,15),NativeGroup167.spec0,NativeGroup167.c0⟩,
  ⟨(7,41801760,1441440,9),NativeGroup169.spec0,NativeGroup169.c0⟩,
  ⟨(5,41801760,720720,21),NativeGroup171.spec0,NativeGroup171.c0⟩,
  ⟨(5,41801760,720720,27),NativeGroup173.spec0,NativeGroup173.c0⟩]
theorem checkSpec128 : excludedFast (buildRaw NativeGroup128.spec0) 128 NativeGroup128.c0=true := NativeGroup128.check0
theorem checkSpec129 : excludedFast (buildRaw NativeGroup129.spec0) 128 NativeGroup129.c0=true := NativeGroup129.check0
theorem checkSpec130 : excludedFast (buildRaw NativeGroup130.spec0) 128 NativeGroup130.c0=true := NativeGroup130.check0
theorem checkSpec132 : excludedFast (buildRaw NativeGroup132.spec0) 128 NativeGroup132.c0=true := NativeGroup132.check0
theorem checkSpec133 : excludedFast (buildRaw NativeGroup133.spec0) 128 NativeGroup133.c0=true := NativeGroup133.check0
theorem checkSpec135 : excludedFast (buildRaw NativeGroup135.spec0) 128 NativeGroup135.c0=true := NativeGroup135.check0
theorem checkSpec137 : excludedFast (buildRaw NativeGroup137.spec0) 128 NativeGroup137.c0=true := NativeGroup137.check0
theorem checkSpec138 : excludedFast (buildRaw NativeGroup138.spec0) 128 NativeGroup138.c0=true := NativeGroup138.check0
theorem checkSpec140 : excludedFast (buildRaw NativeGroup140.spec0) 128 NativeGroup140.c0=true := NativeGroup140.check0
theorem checkSpec143 : excludedFast (buildRaw NativeGroup143.spec0) 128 NativeGroup143.c0=true := NativeGroup143.check0
theorem checkSpec144 : excludedFast (buildRaw NativeGroup144.spec0) 128 NativeGroup144.c0=true := NativeGroup144.check0
theorem checkSpec145 : excludedFast (buildRaw NativeGroup145.spec0) 128 NativeGroup145.c0=true := NativeGroup145.check0
theorem checkSpec146 : excludedFast (buildRaw NativeGroup146.spec0) 128 NativeGroup146.c0=true := NativeGroup146.check0
theorem checkSpec147 : excludedFast (buildRaw NativeGroup147.spec0) 128 NativeGroup147.c0=true := NativeGroup147.check0
theorem checkSpec148 : excludedFast (buildRaw NativeGroup148.spec0) 128 NativeGroup148.c0=true := NativeGroup148.check0
theorem checkSpec149 : excludedFast (buildRaw NativeGroup149.spec0) 128 NativeGroup149.c0=true := NativeGroup149.check0
theorem checkSpec152 : excludedFast (buildRaw NativeGroup152.spec0) 128 NativeGroup152.c0=true := NativeGroup152.check0
theorem checkSpec153 : excludedFast (buildRaw NativeGroup153.spec0) 128 NativeGroup153.c0=true := NativeGroup153.check0
theorem checkSpec154 : excludedFast (buildRaw NativeGroup154.spec0) 128 NativeGroup154.c0=true := NativeGroup154.check0
theorem checkSpec156 : excludedFast (buildRaw NativeGroup156.spec0) 128 NativeGroup156.c0=true := NativeGroup156.check0
theorem checkSpec157 : excludedFast (buildRaw NativeGroup157.spec0) 128 NativeGroup157.c0=true := NativeGroup157.check0
theorem checkSpec158 : excludedFast (buildRaw NativeGroup158.spec0) 128 NativeGroup158.c0=true := NativeGroup158.check0
theorem checkSpec160 : excludedFast (buildRaw NativeGroup160.spec0) 128 NativeGroup160.c0=true := NativeGroup160.check0
theorem checkSpec161 : excludedFast (buildRaw NativeGroup161.spec0) 128 NativeGroup161.c0=true := NativeGroup161.check0
theorem checkSpec163 : excludedFast (buildRaw NativeGroup163.spec0) 128 NativeGroup163.c0=true := NativeGroup163.check0
theorem checkSpec166 : excludedFast (buildRaw NativeGroup166.spec0) 128 NativeGroup166.c0=true := NativeGroup166.check0
theorem checkSpec167 : excludedFast (buildRaw NativeGroup167.spec0) 128 NativeGroup167.c0=true := NativeGroup167.check0
theorem checkSpec169 : excludedFast (buildRaw NativeGroup169.spec0) 128 NativeGroup169.c0=true := NativeGroup169.check0
theorem checkSpec171 : excludedFast (buildRaw NativeGroup171.spec0) 128 NativeGroup171.c0=true := NativeGroup171.check0
theorem checkSpec173 : excludedFast (buildRaw NativeGroup173.spec0) 128 NativeGroup173.c0=true := NativeGroup173.check0
theorem checks29Part1 : entries29Part1.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true := by
  simp only [entries29Part1,List.all_cons,List.all_nil,
    checkSpec128,
    checkSpec129,
    checkSpec130,
    checkSpec132,
    checkSpec133,
    checkSpec135,
    checkSpec137,
    checkSpec138,
    checkSpec140,
    checkSpec143,
    checkSpec144,
    checkSpec145,
    checkSpec146,
    checkSpec147,
    checkSpec148,
    checkSpec149,
    checkSpec152,
    checkSpec153,
    checkSpec154,
    checkSpec156,
    checkSpec157,
    checkSpec158,
    checkSpec160,
    checkSpec161,
    checkSpec163,
    checkSpec166,
    checkSpec167,
    checkSpec169,
    checkSpec171,
    checkSpec173,Bool.and_self]
end Stage53
#print axioms Stage53.checks29Part1
