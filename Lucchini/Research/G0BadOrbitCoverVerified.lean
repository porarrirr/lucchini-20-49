import Lucchini.Research.G0BadOrbitCoverData
namespace Lucchini.G0BadOrbitCover
open G0PackedLeftWord
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
theorem representativeKeysCertified :
    (List.range 21).map (fun j => evalKey 13 (coverRep j)) = pinnedRepresentativeKeys :=
  by decide +kernel
theorem checked65 : shardOK coverRep coverRow 65 = true := by decide +kernel
theorem checked20 : shardOK coverRep coverRow 20 = true := by decide +kernel
theorem checked84 : shardOK coverRep coverRow 84 = true := by decide +kernel
theorem checked148 : shardOK coverRep coverRow 148 = true := by decide +kernel
theorem checked212 : shardOK coverRep coverRow 212 = true := by decide +kernel
theorem checked56 : shardOK coverRep coverRow 56 = true := by decide +kernel
theorem checked120 : shardOK coverRep coverRow 120 = true := by decide +kernel
theorem checked184 : shardOK coverRep coverRow 184 = true := by decide +kernel
theorem checked248 : shardOK coverRep coverRow 248 = true := by decide +kernel
theorem checked44 : shardOK coverRep coverRow 44 = true := by decide +kernel
theorem checked108 : shardOK coverRep coverRow 108 = true := by decide +kernel
theorem checked172 : shardOK coverRep coverRow 172 = true := by decide +kernel
theorem checked236 : shardOK coverRep coverRow 236 = true := by decide +kernel
theorem checked81 : shardOK coverRep coverRow 81 = true := by decide +kernel
theorem checked97 : shardOK coverRep coverRow 97 = true := by decide +kernel
theorem checked113 : shardOK coverRep coverRow 113 = true := by decide +kernel
theorem checked69 : shardOK coverRep coverRow 69 = true := by decide +kernel
theorem checked21 : shardOK coverRep coverRow 21 = true := by decide +kernel
theorem checked229 : shardOK coverRep coverRow 229 = true := by decide +kernel
theorem checked181 : shardOK coverRep coverRow 181 = true := by decide +kernel
theorem checked73 : shardOK coverRep coverRow 73 = true := by decide +kernel
theorem checked217 : shardOK coverRep coverRow 217 = true := by decide +kernel
theorem checked169 : shardOK coverRep coverRow 169 = true := by decide +kernel
theorem checked57 : shardOK coverRep coverRow 57 = true := by decide +kernel
theorem checked77 : shardOK coverRep coverRow 77 = true := by decide +kernel
theorem checked157 : shardOK coverRep coverRow 157 = true := by decide +kernel
theorem checked45 : shardOK coverRep coverRow 45 = true := by decide +kernel
theorem checked253 : shardOK coverRep coverRow 253 = true := by decide +kernel
theorem checked194 : shardOK coverRep coverRow 194 = true := by decide +kernel
theorem checked210 : shardOK coverRep coverRow 210 = true := by decide +kernel
theorem checked226 : shardOK coverRep coverRow 226 = true := by decide +kernel
theorem checked242 : shardOK coverRep coverRow 242 = true := by decide +kernel
theorem checked198 : shardOK coverRep coverRow 198 = true := by decide +kernel
theorem checked22 : shardOK coverRep coverRow 22 = true := by decide +kernel
theorem checked166 : shardOK coverRep coverRow 166 = true := by decide +kernel
theorem checked118 : shardOK coverRep coverRow 118 = true := by decide +kernel
theorem checked202 : shardOK coverRep coverRow 202 = true := by decide +kernel
theorem checked154 : shardOK coverRep coverRow 154 = true := by decide +kernel
theorem checked106 : shardOK coverRep coverRow 106 = true := by decide +kernel
theorem checked58 : shardOK coverRep coverRow 58 = true := by decide +kernel
theorem checked206 : shardOK coverRep coverRow 206 = true := by decide +kernel
theorem checked94 : shardOK coverRep coverRow 94 = true := by decide +kernel
theorem checked46 : shardOK coverRep coverRow 46 = true := by decide +kernel
theorem checked190 : shardOK coverRep coverRow 190 = true := by decide +kernel
theorem checked131 : shardOK coverRep coverRow 131 = true := by decide +kernel
theorem checked147 : shardOK coverRep coverRow 147 = true := by decide +kernel
theorem checked163 : shardOK coverRep coverRow 163 = true := by decide +kernel
theorem checked179 : shardOK coverRep coverRow 179 = true := by decide +kernel
theorem checked135 : shardOK coverRep coverRow 135 = true := by decide +kernel
theorem checked23 : shardOK coverRep coverRow 23 = true := by decide +kernel
theorem checked103 : shardOK coverRep coverRow 103 = true := by decide +kernel
theorem checked247 : shardOK coverRep coverRow 247 = true := by decide +kernel
theorem checked139 : shardOK coverRep coverRow 139 = true := by decide +kernel
theorem checked91 : shardOK coverRep coverRow 91 = true := by decide +kernel
theorem checked235 : shardOK coverRep coverRow 235 = true := by decide +kernel
theorem checked59 : shardOK coverRep coverRow 59 = true := by decide +kernel
theorem checked143 : shardOK coverRep coverRow 143 = true := by decide +kernel
theorem checked223 : shardOK coverRep coverRow 223 = true := by decide +kernel
theorem checked47 : shardOK coverRep coverRow 47 = true := by decide +kernel
theorem checked127 : shardOK coverRep coverRow 127 = true := by decide +kernel
theorem allShards (h : Nat) (hh : h ∈ complementCodes) : shardOK coverRep coverRow h = true := by
  change h ∈ [65, 20, 84, 148, 212, 56, 120, 184, 248, 44, 108, 172, 236, 81, 97, 113, 69, 21, 229, 181, 73, 217, 169, 57, 77, 157, 45, 253, 194, 210, 226, 242, 198, 22, 166, 118, 202, 154, 106, 58, 206, 94, 46, 190, 131, 147, 163, 179, 135, 23, 103, 247, 139, 91, 235, 59, 143, 223, 47, 127] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked65
  · exact checked20
  · exact checked84
  · exact checked148
  · exact checked212
  · exact checked56
  · exact checked120
  · exact checked184
  · exact checked248
  · exact checked44
  · exact checked108
  · exact checked172
  · exact checked236
  · exact checked81
  · exact checked97
  · exact checked113
  · exact checked69
  · exact checked21
  · exact checked229
  · exact checked181
  · exact checked73
  · exact checked217
  · exact checked169
  · exact checked57
  · exact checked77
  · exact checked157
  · exact checked45
  · exact checked253
  · exact checked194
  · exact checked210
  · exact checked226
  · exact checked242
  · exact checked198
  · exact checked22
  · exact checked166
  · exact checked118
  · exact checked202
  · exact checked154
  · exact checked106
  · exact checked58
  · exact checked206
  · exact checked94
  · exact checked46
  · exact checked190
  · exact checked131
  · exact checked147
  · exact checked163
  · exact checked179
  · exact checked135
  · exact checked23
  · exact checked103
  · exact checked247
  · exact checked139
  · exact checked91
  · exact checked235
  · exact checked59
  · exact checked143
  · exact checked223
  · exact checked47
  · exact checked127
theorem closedCover (q : CrownF4.Q) (hne : q ≠ 1) (hb : q^4 = 1 ∧ ¬ CrownF4.good q) :
    ∃ j < 21, ∃ s : CrownF4.Q, q*s = s*evalWord 13 (coverRep j) := cover coverRep coverRow allShards q hne hb
end Lucchini.G0BadOrbitCover
