import ExactPath.IntervalExperimentStage10Closure10_00000
import ExactPath.IntervalExperimentStage10Closure10_00001
import ExactPath.IntervalExperimentStage10Closure10_00002
import ExactPath.IntervalExperimentStage10Closure10_00003
import ExactPath.IntervalExperimentStage10Closure10_00004
import ExactPath.IntervalExperimentStage10Closure10_00005
import ExactPath.IntervalExperimentStage10Closure10_00006
import ExactPath.IntervalExperimentFastAssembly

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastRect10_1_0000007 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000008 fastRect10_1_0000009 fastRect10_1_0000010
theorem fastRect10_1_0000006 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000007 fastRect10_1_0000011 fastRect10_1_0000012
theorem fastRect10_1_0000015 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000016 fastRect10_1_0000017 fastRect10_1_0000018
theorem fastRect10_1_0000014 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000015 fastRect10_1_0000019 fastRect10_1_0000020
theorem fastRect10_1_0000005 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000006 fastRect10_1_0000013 fastRect10_1_0000014
theorem fastRect10_1_0000023 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000024 fastRect10_1_0000025 fastRect10_1_0000026
theorem fastRect10_1_0000028 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000029 fastRect10_1_0000030 fastRect10_1_0000031
theorem fastRect10_1_0000022 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000023 fastRect10_1_0000027 fastRect10_1_0000028
theorem fastRect10_1_0000004 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000005 fastRect10_1_0000021 fastRect10_1_0000022
theorem fastRect10_1_0000035 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000036 fastRect10_1_0000037 fastRect10_1_0000038
theorem fastRect10_1_0000041 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000042 fastRect10_1_0000043 fastRect10_1_0000044
theorem fastRect10_1_0000040 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000041 fastRect10_1_0000045 fastRect10_1_0000046
theorem fastRect10_1_0000034 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000035 fastRect10_1_0000039 fastRect10_1_0000040
theorem fastRect10_1_0000050 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000051 fastRect10_1_0000052 fastRect10_1_0000053
theorem fastRect10_1_0000049 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000050 fastRect10_1_0000054 fastRect10_1_0000055
theorem fastRect10_1_0000057 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000058 fastRect10_1_0000059 fastRect10_1_0000060
theorem fastRect10_1_0000048 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000049 fastRect10_1_0000056 fastRect10_1_0000057
theorem fastRect10_1_0000033 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000034 fastRect10_1_0000047 fastRect10_1_0000048
theorem fastRect10_1_0000003 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000004 fastRect10_1_0000032 fastRect10_1_0000033
theorem fastRect10_1_0000065 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000066 fastRect10_1_0000067 fastRect10_1_0000068
theorem fastRect10_1_0000070 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000071 fastRect10_1_0000072 fastRect10_1_0000073
theorem fastRect10_1_0000064 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000065 fastRect10_1_0000069 fastRect10_1_0000070
theorem fastRect10_1_0000076 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000077 fastRect10_1_0000078 fastRect10_1_0000079
theorem fastRect10_1_0000081 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000082 fastRect10_1_0000083 fastRect10_1_0000084
theorem fastRect10_1_0000075 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000076 fastRect10_1_0000080 fastRect10_1_0000081
theorem fastRect10_1_0000063 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000064 fastRect10_1_0000074 fastRect10_1_0000075
theorem fastRect10_1_0000089 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000090 fastRect10_1_0000091 fastRect10_1_0000092
theorem fastRect10_1_0000088 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000089 fastRect10_1_0000093 fastRect10_1_0000094
theorem fastRect10_1_0000096 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000097 fastRect10_1_0000098 fastRect10_1_0000099
theorem fastRect10_1_0000087 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000088 fastRect10_1_0000095 fastRect10_1_0000096
theorem fastRect10_1_0000102 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000103 fastRect10_1_0000104 fastRect10_1_0000105
theorem fastRect10_1_0000107 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000108 fastRect10_1_0000109 fastRect10_1_0000110
theorem fastRect10_1_0000101 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000102 fastRect10_1_0000106 fastRect10_1_0000107
theorem fastRect10_1_0000086 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000087 fastRect10_1_0000100 fastRect10_1_0000101
theorem fastRect10_1_0000062 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000063 fastRect10_1_0000085 fastRect10_1_0000086
theorem fastRect10_1_0000002 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000003 fastRect10_1_0000061 fastRect10_1_0000062
theorem fastRect10_1_0000116 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000117 fastRect10_1_0000118 fastRect10_1_0000119
theorem fastRect10_1_0000121 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000122 fastRect10_1_0000123 fastRect10_1_0000124
theorem fastRect10_1_0000115 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000116 fastRect10_1_0000120 fastRect10_1_0000121
theorem fastRect10_1_0000127 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000128 fastRect10_1_0000129 fastRect10_1_0000130
theorem fastRect10_1_0000132 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000133 fastRect10_1_0000134 fastRect10_1_0000135
theorem fastRect10_1_0000126 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000127 fastRect10_1_0000131 fastRect10_1_0000132
theorem fastRect10_1_0000114 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000115 fastRect10_1_0000125 fastRect10_1_0000126
theorem fastRect10_1_0000139 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000140 fastRect10_1_0000141 fastRect10_1_0000142
theorem fastRect10_1_0000144 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000145 fastRect10_1_0000146 fastRect10_1_0000147
theorem fastRect10_1_0000138 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000139 fastRect10_1_0000143 fastRect10_1_0000144
theorem fastRect10_1_0000150 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000151 fastRect10_1_0000152 fastRect10_1_0000153
theorem fastRect10_1_0000155 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000156 fastRect10_1_0000157 fastRect10_1_0000158
theorem fastRect10_1_0000149 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000150 fastRect10_1_0000154 fastRect10_1_0000155
theorem fastRect10_1_0000137 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000138 fastRect10_1_0000148 fastRect10_1_0000149
theorem fastRect10_1_0000113 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000114 fastRect10_1_0000136 fastRect10_1_0000137
theorem fastRect10_1_0000163 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000164 fastRect10_1_0000165 fastRect10_1_0000166
theorem fastRect10_1_0000168 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000169 fastRect10_1_0000170 fastRect10_1_0000171
theorem fastRect10_1_0000162 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000163 fastRect10_1_0000167 fastRect10_1_0000168
theorem fastRect10_1_0000174 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000175 fastRect10_1_0000176 fastRect10_1_0000177
theorem fastRect10_1_0000179 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000180 fastRect10_1_0000181 fastRect10_1_0000182
theorem fastRect10_1_0000173 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000174 fastRect10_1_0000178 fastRect10_1_0000179
theorem fastRect10_1_0000161 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000162 fastRect10_1_0000172 fastRect10_1_0000173
theorem fastRect10_1_0000186 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000187 fastRect10_1_0000188 fastRect10_1_0000189
theorem fastRect10_1_0000191 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000192 fastRect10_1_0000193 fastRect10_1_0000194
theorem fastRect10_1_0000185 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000186 fastRect10_1_0000190 fastRect10_1_0000191
theorem fastRect10_1_0000197 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000198 fastRect10_1_0000199 fastRect10_1_0000200
theorem fastRect10_1_0000202 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000203 fastRect10_1_0000204 fastRect10_1_0000205
theorem fastRect10_1_0000196 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000197 fastRect10_1_0000201 fastRect10_1_0000202
theorem fastRect10_1_0000184 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000185 fastRect10_1_0000195 fastRect10_1_0000196
theorem fastRect10_1_0000160 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000161 fastRect10_1_0000183 fastRect10_1_0000184
theorem fastRect10_1_0000112 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000113 fastRect10_1_0000159 fastRect10_1_0000160
theorem fastRect10_1_0000001 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000002 fastRect10_1_0000111 fastRect10_1_0000112
theorem fastRect10_1_0000212 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000213 fastRect10_1_0000214 fastRect10_1_0000215
theorem fastRect10_1_0000217 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000218 fastRect10_1_0000219 fastRect10_1_0000220
theorem fastRect10_1_0000211 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000212 fastRect10_1_0000216 fastRect10_1_0000217
theorem fastRect10_1_0000225 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000226 fastRect10_1_0000227 fastRect10_1_0000228
theorem fastRect10_1_0000222 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000223 fastRect10_1_0000224 fastRect10_1_0000225
theorem fastRect10_1_0000210 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000211 fastRect10_1_0000221 fastRect10_1_0000222
theorem fastRect10_1_0000232 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000233 fastRect10_1_0000234 fastRect10_1_0000235
theorem fastRect10_1_0000237 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000238 fastRect10_1_0000239 fastRect10_1_0000240
theorem fastRect10_1_0000231 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000232 fastRect10_1_0000236 fastRect10_1_0000237
theorem fastRect10_1_0000243 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000244 fastRect10_1_0000245 fastRect10_1_0000246
theorem fastRect10_1_0000248 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000249 fastRect10_1_0000250 fastRect10_1_0000251
theorem fastRect10_1_0000242 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000243 fastRect10_1_0000247 fastRect10_1_0000248
theorem fastRect10_1_0000230 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000231 fastRect10_1_0000241 fastRect10_1_0000242
theorem fastRect10_1_0000209 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000210 fastRect10_1_0000229 fastRect10_1_0000230
theorem fastRect10_1_0000256 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000257 fastRect10_1_0000258 fastRect10_1_0000259
theorem fastRect10_1_0000261 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000262 fastRect10_1_0000263 fastRect10_1_0000264
theorem fastRect10_1_0000255 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000256 fastRect10_1_0000260 fastRect10_1_0000261
theorem fastRect10_1_0000267 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000268 fastRect10_1_0000269 fastRect10_1_0000270
theorem fastRect10_1_0000272 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000273 fastRect10_1_0000274 fastRect10_1_0000275
theorem fastRect10_1_0000266 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000267 fastRect10_1_0000271 fastRect10_1_0000272
theorem fastRect10_1_0000254 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000255 fastRect10_1_0000265 fastRect10_1_0000266
theorem fastRect10_1_0000279 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000280 fastRect10_1_0000281 fastRect10_1_0000282
theorem fastRect10_1_0000284 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000285 fastRect10_1_0000286 fastRect10_1_0000287
theorem fastRect10_1_0000278 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000279 fastRect10_1_0000283 fastRect10_1_0000284
theorem fastRect10_1_0000290 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000291 fastRect10_1_0000292 fastRect10_1_0000293
theorem fastRect10_1_0000295 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000296 fastRect10_1_0000297 fastRect10_1_0000298
theorem fastRect10_1_0000289 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000290 fastRect10_1_0000294 fastRect10_1_0000295
theorem fastRect10_1_0000277 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000278 fastRect10_1_0000288 fastRect10_1_0000289
theorem fastRect10_1_0000253 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000254 fastRect10_1_0000276 fastRect10_1_0000277
theorem fastRect10_1_0000208 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000209 fastRect10_1_0000252 fastRect10_1_0000253
theorem fastRect10_1_0000304 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000305 fastRect10_1_0000306 fastRect10_1_0000307
theorem fastRect10_1_0000309 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000310 fastRect10_1_0000311 fastRect10_1_0000312
theorem fastRect10_1_0000303 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000304 fastRect10_1_0000308 fastRect10_1_0000309
theorem fastRect10_1_0000316 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,false,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000317 fastRect10_1_0000318 fastRect10_1_0000319
theorem fastRect10_1_0000315 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000316 fastRect10_1_0000320 fastRect10_1_0000321
theorem fastRect10_1_0000323 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000324 fastRect10_1_0000325 fastRect10_1_0000326
theorem fastRect10_1_0000314 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000315 fastRect10_1_0000322 fastRect10_1_0000323
theorem fastRect10_1_0000302 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000303 fastRect10_1_0000313 fastRect10_1_0000314
theorem fastRect10_1_0000330 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000331 fastRect10_1_0000332 fastRect10_1_0000333
theorem fastRect10_1_0000329 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000330 fastRect10_1_0000334 fastRect10_1_0000335
theorem fastRect10_1_0000338 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000339 fastRect10_1_0000340 fastRect10_1_0000341
theorem fastRect10_1_0000343 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000344 fastRect10_1_0000345 fastRect10_1_0000346
theorem fastRect10_1_0000337 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000338 fastRect10_1_0000342 fastRect10_1_0000343
theorem fastRect10_1_0000328 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000329 fastRect10_1_0000336 fastRect10_1_0000337
theorem fastRect10_1_0000301 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000302 fastRect10_1_0000327 fastRect10_1_0000328
theorem fastRect10_1_0000351 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,false,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000352 fastRect10_1_0000353 fastRect10_1_0000354
theorem fastRect10_1_0000356 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,false,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000357 fastRect10_1_0000358 fastRect10_1_0000359
theorem fastRect10_1_0000350 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000351 fastRect10_1_0000355 fastRect10_1_0000356
theorem fastRect10_1_0000362 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,false,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000363 fastRect10_1_0000364 fastRect10_1_0000365
theorem fastRect10_1_0000367 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,false,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000368 fastRect10_1_0000369 fastRect10_1_0000370
theorem fastRect10_1_0000361 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000362 fastRect10_1_0000366 fastRect10_1_0000367
theorem fastRect10_1_0000349 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000350 fastRect10_1_0000360 fastRect10_1_0000361
theorem fastRect10_1_0000374 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,false,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000375 fastRect10_1_0000376 fastRect10_1_0000377
theorem fastRect10_1_0000379 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,false,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000380 fastRect10_1_0000381 fastRect10_1_0000382
theorem fastRect10_1_0000373 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000374 fastRect10_1_0000378 fastRect10_1_0000379
theorem fastRect10_1_0000385 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,true,false]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000386 fastRect10_1_0000387 fastRect10_1_0000388
theorem fastRect10_1_0000390 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000391 fastRect10_1_0000392 fastRect10_1_0000393
theorem fastRect10_1_0000384 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000385 fastRect10_1_0000389 fastRect10_1_0000390
theorem fastRect10_1_0000372 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000373 fastRect10_1_0000383 fastRect10_1_0000384
theorem fastRect10_1_0000348 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000349 fastRect10_1_0000371 fastRect10_1_0000372
theorem fastRect10_1_0000300 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000301 fastRect10_1_0000347 fastRect10_1_0000348
theorem fastRect10_1_0000207 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true]) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000208 fastRect10_1_0000299 fastRect10_1_0000300
theorem fastRect10_1_0000000 : shiftRectangle masks 10 1 ((catalogue 9).subtree []) ((catalogue 1).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_1_0000001 fastRect10_1_0000206 fastRect10_1_0000207
theorem fastRect10_2_0000003 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,false,false]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000004 fastRect10_2_0000005 fastRect10_2_0000006
theorem fastRect10_2_0000008 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,false,true]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000009 fastRect10_2_0000010 fastRect10_2_0000011
theorem fastRect10_2_0000002 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,false]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000003 fastRect10_2_0000007 fastRect10_2_0000008
theorem fastRect10_2_0000014 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,true,false]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000015 fastRect10_2_0000016 fastRect10_2_0000017
theorem fastRect10_2_0000013 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,true]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000014 fastRect10_2_0000018 fastRect10_2_0000019
theorem fastRect10_2_0000001 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000002 fastRect10_2_0000012 fastRect10_2_0000013
theorem fastRect10_2_0000022 : shiftRectangle masks 10 2 ((catalogue 8).subtree [true,false]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000023 fastRect10_2_0000024 fastRect10_2_0000025
theorem fastRect10_2_0000027 : shiftRectangle masks 10 2 ((catalogue 8).subtree [true,true]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000028 fastRect10_2_0000029 fastRect10_2_0000030
theorem fastRect10_2_0000021 : shiftRectangle masks 10 2 ((catalogue 8).subtree [true]) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000022 fastRect10_2_0000026 fastRect10_2_0000027
theorem fastRect10_2_0000000 : shiftRectangle masks 10 2 ((catalogue 8).subtree []) ((catalogue 2).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_2_0000001 fastRect10_2_0000020 fastRect10_2_0000021
theorem fastRect10_3_0000001 : shiftRectangle masks 10 3 ((catalogue 7).subtree [false]) ((catalogue 3).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_3_0000002 fastRect10_3_0000003 fastRect10_3_0000004
theorem fastRect10_3_0000000 : shiftRectangle masks 10 3 ((catalogue 7).subtree []) ((catalogue 3).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_3_0000001 fastRect10_3_0000005 fastRect10_3_0000006
theorem fastRect10_4_0000001 : shiftRectangle masks 10 4 ((catalogue 6).subtree [false]) ((catalogue 4).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_4_0000002 fastRect10_4_0000003 fastRect10_4_0000004
theorem fastRect10_4_0000000 : shiftRectangle masks 10 4 ((catalogue 6).subtree []) ((catalogue 4).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_4_0000001 fastRect10_4_0000005 fastRect10_4_0000006
theorem fastRect10_5_0000001 : shiftRectangle masks 10 5 ((catalogue 5).subtree [false]) ((catalogue 5).subtree [])=true :=
  shiftRectangle_inner_node fastRect10_5_0000002 fastRect10_5_0000003 fastRect10_5_0000004
theorem fastRect10_5_0000000 : shiftRectangle masks 10 5 ((catalogue 5).subtree []) ((catalogue 5).subtree [])=true :=
  shiftRectangle_outer_node fastRect10_5_0000001 fastRect10_5_0000005 fastRect10_5_0000006
theorem fastRect10_6_0000001 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) ((catalogue 6).subtree [false])=true :=
  shiftRectangle_inner_node fastRect10_6_0000002 fastRect10_6_0000003 fastRect10_6_0000004
theorem fastRect10_6_0000006 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) ((catalogue 6).subtree [true])=true :=
  shiftRectangle_inner_node fastRect10_6_0000007 fastRect10_6_0000008 fastRect10_6_0000009
theorem fastRect10_6_0000000 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) ((catalogue 6).subtree [])=true :=
  shiftRectangle_inner_node fastRect10_6_0000001 fastRect10_6_0000005 fastRect10_6_0000006
theorem fastRect10_7_0000001 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) ((catalogue 7).subtree [false])=true :=
  shiftRectangle_inner_node fastRect10_7_0000002 fastRect10_7_0000003 fastRect10_7_0000004
theorem fastRect10_7_0000006 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) ((catalogue 7).subtree [true])=true :=
  shiftRectangle_inner_node fastRect10_7_0000007 fastRect10_7_0000008 fastRect10_7_0000009
theorem fastRect10_7_0000000 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) ((catalogue 7).subtree [])=true :=
  shiftRectangle_inner_node fastRect10_7_0000001 fastRect10_7_0000005 fastRect10_7_0000006
theorem fastRect10_8_0000002 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [false,false])=true :=
  shiftRectangle_inner_node fastRect10_8_0000003 fastRect10_8_0000004 fastRect10_8_0000005
theorem fastRect10_8_0000007 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [false,true])=true :=
  shiftRectangle_inner_node fastRect10_8_0000008 fastRect10_8_0000009 fastRect10_8_0000010
theorem fastRect10_8_0000001 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [false])=true :=
  shiftRectangle_inner_node fastRect10_8_0000002 fastRect10_8_0000006 fastRect10_8_0000007
theorem fastRect10_8_0000013 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [true,false])=true :=
  shiftRectangle_inner_node fastRect10_8_0000014 fastRect10_8_0000015 fastRect10_8_0000016
theorem fastRect10_8_0000018 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [true,true])=true :=
  shiftRectangle_inner_node fastRect10_8_0000019 fastRect10_8_0000020 fastRect10_8_0000021
theorem fastRect10_8_0000012 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [true])=true :=
  shiftRectangle_inner_node fastRect10_8_0000013 fastRect10_8_0000017 fastRect10_8_0000018
theorem fastRect10_8_0000000 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [])=true :=
  shiftRectangle_inner_node fastRect10_8_0000001 fastRect10_8_0000011 fastRect10_8_0000012
theorem fastRect10_9_0000004 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,false,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000005 fastRect10_9_0000006 fastRect10_9_0000007
theorem fastRect10_9_0000009 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,false,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000010 fastRect10_9_0000011 fastRect10_9_0000012
theorem fastRect10_9_0000003 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000004 fastRect10_9_0000008 fastRect10_9_0000009
theorem fastRect10_9_0000015 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,true,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000016 fastRect10_9_0000017 fastRect10_9_0000018
theorem fastRect10_9_0000020 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,true,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000021 fastRect10_9_0000022 fastRect10_9_0000023
theorem fastRect10_9_0000014 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000015 fastRect10_9_0000019 fastRect10_9_0000020
theorem fastRect10_9_0000002 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000003 fastRect10_9_0000013 fastRect10_9_0000014
theorem fastRect10_9_0000027 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,false,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000028 fastRect10_9_0000029 fastRect10_9_0000030
theorem fastRect10_9_0000032 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,false,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000033 fastRect10_9_0000034 fastRect10_9_0000035
theorem fastRect10_9_0000026 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000027 fastRect10_9_0000031 fastRect10_9_0000032
theorem fastRect10_9_0000038 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,true,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000039 fastRect10_9_0000040 fastRect10_9_0000041
theorem fastRect10_9_0000043 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,true,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000044 fastRect10_9_0000045 fastRect10_9_0000046
theorem fastRect10_9_0000037 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000038 fastRect10_9_0000042 fastRect10_9_0000043
theorem fastRect10_9_0000025 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000026 fastRect10_9_0000036 fastRect10_9_0000037
theorem fastRect10_9_0000001 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000002 fastRect10_9_0000024 fastRect10_9_0000025
theorem fastRect10_9_0000051 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,false,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000052 fastRect10_9_0000053 fastRect10_9_0000054
theorem fastRect10_9_0000056 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,false,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000057 fastRect10_9_0000058 fastRect10_9_0000059
theorem fastRect10_9_0000050 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000051 fastRect10_9_0000055 fastRect10_9_0000056
theorem fastRect10_9_0000062 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,true,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000063 fastRect10_9_0000064 fastRect10_9_0000065
theorem fastRect10_9_0000067 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,true,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000068 fastRect10_9_0000069 fastRect10_9_0000070
theorem fastRect10_9_0000061 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000062 fastRect10_9_0000066 fastRect10_9_0000067
theorem fastRect10_9_0000049 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000050 fastRect10_9_0000060 fastRect10_9_0000061
theorem fastRect10_9_0000074 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,false,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000075 fastRect10_9_0000076 fastRect10_9_0000077
theorem fastRect10_9_0000079 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,false,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000080 fastRect10_9_0000081 fastRect10_9_0000082
theorem fastRect10_9_0000073 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000074 fastRect10_9_0000078 fastRect10_9_0000079
theorem fastRect10_9_0000085 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,true,false])=true :=
  shiftRectangle_inner_node fastRect10_9_0000086 fastRect10_9_0000087 fastRect10_9_0000088
theorem fastRect10_9_0000090 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,true,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000091 fastRect10_9_0000092 fastRect10_9_0000093
theorem fastRect10_9_0000084 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000085 fastRect10_9_0000089 fastRect10_9_0000090
theorem fastRect10_9_0000072 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000073 fastRect10_9_0000083 fastRect10_9_0000084
theorem fastRect10_9_0000048 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true])=true :=
  shiftRectangle_inner_node fastRect10_9_0000049 fastRect10_9_0000071 fastRect10_9_0000072
theorem fastRect10_9_0000000 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [])=true :=
  shiftRectangle_inner_node fastRect10_9_0000001 fastRect10_9_0000047 fastRect10_9_0000048

end
end ExactPath.IntervalExperiment.Kernel.Stage10
