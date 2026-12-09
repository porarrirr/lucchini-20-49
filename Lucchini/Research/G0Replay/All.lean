import Lucchini.Research.G0Replay.Row65
import Lucchini.Research.G0Replay.Row20
import Lucchini.Research.G0Replay.Row84
import Lucchini.Research.G0Replay.Row148
import Lucchini.Research.G0Replay.Row212
import Lucchini.Research.G0Replay.Row56
import Lucchini.Research.G0Replay.Row120
import Lucchini.Research.G0Replay.Row184
import Lucchini.Research.G0Replay.Row248
import Lucchini.Research.G0Replay.Row44
import Lucchini.Research.G0Replay.Row108
import Lucchini.Research.G0Replay.Row172
import Lucchini.Research.G0Replay.Row236
import Lucchini.Research.G0Replay.Row81
import Lucchini.Research.G0Replay.Row97
import Lucchini.Research.G0Replay.Row113
import Lucchini.Research.G0Replay.Row69
import Lucchini.Research.G0Replay.Row21
import Lucchini.Research.G0Replay.Row229
import Lucchini.Research.G0Replay.Row181
import Lucchini.Research.G0Replay.Row73
import Lucchini.Research.G0Replay.Row217
import Lucchini.Research.G0Replay.Row169
import Lucchini.Research.G0Replay.Row57
import Lucchini.Research.G0Replay.Row77
import Lucchini.Research.G0Replay.Row157
import Lucchini.Research.G0Replay.Row45
import Lucchini.Research.G0Replay.Row253
import Lucchini.Research.G0Replay.Row194
import Lucchini.Research.G0Replay.Row210
import Lucchini.Research.G0Replay.Row226
import Lucchini.Research.G0Replay.Row242
import Lucchini.Research.G0Replay.Row198
import Lucchini.Research.G0Replay.Row22
import Lucchini.Research.G0Replay.Row166
import Lucchini.Research.G0Replay.Row118
import Lucchini.Research.G0Replay.Row202
import Lucchini.Research.G0Replay.Row154
import Lucchini.Research.G0Replay.Row106
import Lucchini.Research.G0Replay.Row58
import Lucchini.Research.G0Replay.Row206
import Lucchini.Research.G0Replay.Row94
import Lucchini.Research.G0Replay.Row46
import Lucchini.Research.G0Replay.Row190
import Lucchini.Research.G0Replay.Row131
import Lucchini.Research.G0Replay.Row147
import Lucchini.Research.G0Replay.Row163
import Lucchini.Research.G0Replay.Row179
import Lucchini.Research.G0Replay.Row135
import Lucchini.Research.G0Replay.Row23
import Lucchini.Research.G0Replay.Row103
import Lucchini.Research.G0Replay.Row247
import Lucchini.Research.G0Replay.Row139
import Lucchini.Research.G0Replay.Row91
import Lucchini.Research.G0Replay.Row235
import Lucchini.Research.G0Replay.Row59
import Lucchini.Research.G0Replay.Row143
import Lucchini.Research.G0Replay.Row223
import Lucchini.Research.G0Replay.Row47
import Lucchini.Research.G0Replay.Row127

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

theorem normal_all (r : Nat) (hr : r ∈ rowKeys) : normalBlock r = true := by
  simp only [rowKeys, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact normal65
  · exact normal20
  · exact normal84
  · exact normal148
  · exact normal212
  · exact normal56
  · exact normal120
  · exact normal184
  · exact normal248
  · exact normal44
  · exact normal108
  · exact normal172
  · exact normal236
  · exact normal81
  · exact normal97
  · exact normal113
  · exact normal69
  · exact normal21
  · exact normal229
  · exact normal181
  · exact normal73
  · exact normal217
  · exact normal169
  · exact normal57
  · exact normal77
  · exact normal157
  · exact normal45
  · exact normal253
  · exact normal194
  · exact normal210
  · exact normal226
  · exact normal242
  · exact normal198
  · exact normal22
  · exact normal166
  · exact normal118
  · exact normal202
  · exact normal154
  · exact normal106
  · exact normal58
  · exact normal206
  · exact normal94
  · exact normal46
  · exact normal190
  · exact normal131
  · exact normal147
  · exact normal163
  · exact normal179
  · exact normal135
  · exact normal23
  · exact normal103
  · exact normal247
  · exact normal139
  · exact normal91
  · exact normal235
  · exact normal59
  · exact normal143
  · exact normal223
  · exact normal47
  · exact normal127

theorem relation_all (r : Nat) (hr : r ∈ rowKeys) : relationBlock r = true := by
  simp only [rowKeys, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact relation65
  · exact relation20
  · exact relation84
  · exact relation148
  · exact relation212
  · exact relation56
  · exact relation120
  · exact relation184
  · exact relation248
  · exact relation44
  · exact relation108
  · exact relation172
  · exact relation236
  · exact relation81
  · exact relation97
  · exact relation113
  · exact relation69
  · exact relation21
  · exact relation229
  · exact relation181
  · exact relation73
  · exact relation217
  · exact relation169
  · exact relation57
  · exact relation77
  · exact relation157
  · exact relation45
  · exact relation253
  · exact relation194
  · exact relation210
  · exact relation226
  · exact relation242
  · exact relation198
  · exact relation22
  · exact relation166
  · exact relation118
  · exact relation202
  · exact relation154
  · exact relation106
  · exact relation58
  · exact relation206
  · exact relation94
  · exact relation46
  · exact relation190
  · exact relation131
  · exact relation147
  · exact relation163
  · exact relation179
  · exact relation135
  · exact relation23
  · exact relation103
  · exact relation247
  · exact relation139
  · exact relation91
  · exact relation235
  · exact relation59
  · exact relation143
  · exact relation223
  · exact relation47
  · exact relation127

theorem fourth_all (r : Nat) (hr : r ∈ rowKeys) : fourthBlock r = true := by
  simp only [rowKeys, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourth65
  · exact fourth20
  · exact fourth84
  · exact fourth148
  · exact fourth212
  · exact fourth56
  · exact fourth120
  · exact fourth184
  · exact fourth248
  · exact fourth44
  · exact fourth108
  · exact fourth172
  · exact fourth236
  · exact fourth81
  · exact fourth97
  · exact fourth113
  · exact fourth69
  · exact fourth21
  · exact fourth229
  · exact fourth181
  · exact fourth73
  · exact fourth217
  · exact fourth169
  · exact fourth57
  · exact fourth77
  · exact fourth157
  · exact fourth45
  · exact fourth253
  · exact fourth194
  · exact fourth210
  · exact fourth226
  · exact fourth242
  · exact fourth198
  · exact fourth22
  · exact fourth166
  · exact fourth118
  · exact fourth202
  · exact fourth154
  · exact fourth106
  · exact fourth58
  · exact fourth206
  · exact fourth94
  · exact fourth46
  · exact fourth190
  · exact fourth131
  · exact fourth147
  · exact fourth163
  · exact fourth179
  · exact fourth135
  · exact fourth23
  · exact fourth103
  · exact fourth247
  · exact fourth139
  · exact fourth91
  · exact fourth235
  · exact fourth59
  · exact fourth143
  · exact fourth223
  · exact fourth47
  · exact fourth127

theorem norm_all (r : Nat) (hr : r ∈ rowKeys) : normBlock r = true := by
  simp only [rowKeys, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact norm65
  · exact norm20
  · exact norm84
  · exact norm148
  · exact norm212
  · exact norm56
  · exact norm120
  · exact norm184
  · exact norm248
  · exact norm44
  · exact norm108
  · exact norm172
  · exact norm236
  · exact norm81
  · exact norm97
  · exact norm113
  · exact norm69
  · exact norm21
  · exact norm229
  · exact norm181
  · exact norm73
  · exact norm217
  · exact norm169
  · exact norm57
  · exact norm77
  · exact norm157
  · exact norm45
  · exact norm253
  · exact norm194
  · exact norm210
  · exact norm226
  · exact norm242
  · exact norm198
  · exact norm22
  · exact norm166
  · exact norm118
  · exact norm202
  · exact norm154
  · exact norm106
  · exact norm58
  · exact norm206
  · exact norm94
  · exact norm46
  · exact norm190
  · exact norm131
  · exact norm147
  · exact norm163
  · exact norm179
  · exact norm135
  · exact norm23
  · exact norm103
  · exact norm247
  · exact norm139
  · exact norm91
  · exact norm235
  · exact norm59
  · exact norm143
  · exact norm223
  · exact norm47
  · exact norm127

end Lucchini.G0Replay
