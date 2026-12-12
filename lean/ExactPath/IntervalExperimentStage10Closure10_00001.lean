import ExactPath.IntervalExperimentStage10Data
import ExactPath.IntervalExperimentBitsetTransforms

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastRect10_1_0000099 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000100 : shiftRectangle masks 10 1 (KeyTree.node .nil 4158721308561715158 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000103 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000104 : shiftRectangle masks 10 1 (KeyTree.node .nil 4162483908745284856 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000105 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000106 : shiftRectangle masks 10 1 (KeyTree.node .nil 4227278730355079826 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000108 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000109 : shiftRectangle masks 10 1 (KeyTree.node .nil 5190233018585526418 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000110 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000111 : shiftRectangle masks 10 1 (KeyTree.node .nil 5194268055045638819 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000117 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000118 : shiftRectangle masks 10 1 (KeyTree.node .nil 5194556239857370036 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000119 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000120 : shiftRectangle masks 10 1 (KeyTree.node .nil 5194845449815496867 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000122 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000123 : shiftRectangle masks 10 1 (KeyTree.node .nil 5195149339707524822 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000124 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000125 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199183259188427478 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000128 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000129 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199184384943501543 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000130 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000131 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199184446053027337 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000133 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000134 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199185571570390793 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000135 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,false,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000136 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199454517580920500 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000140 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000141 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199472526130461671 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000142 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000143 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199473642889662456 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000145 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000146 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199489404511469065 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000147 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000148 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199489408908879642 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000151 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000152 : shiftRectangle masks 10 1 (KeyTree.node .nil 5199778667075049515 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000153 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000154 : shiftRectangle masks 10 1 (KeyTree.node .nil 5264573492978425780 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000156 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000157 : shiftRectangle masks 10 1 (KeyTree.node .nil 5268891003572619939 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000158 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,false,true,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000159 : shiftRectangle masks 10 1 (KeyTree.node .nil 5269182503844814243 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000164 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000165 : shiftRectangle masks 10 1 (KeyTree.node .nil 5272946277549963222 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000166 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000167 : shiftRectangle masks 10 1 (KeyTree.node .nil 5272947468777033481 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000169 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000170 : shiftRectangle masks 10 1 (KeyTree.node .nil 5273520308855208406 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000171 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000172 : shiftRectangle masks 10 1 (KeyTree.node .nil 5273524793644592871 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000175 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000176 : shiftRectangle masks 10 1 (KeyTree.node .nil 5273813000081822695 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000177 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000178 : shiftRectangle masks 10 1 (KeyTree.node .nil 5277845733395273720 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000180 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000181 : shiftRectangle masks 10 1 (KeyTree.node .nil 5277846858930470665 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000182 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,false,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000183 : shiftRectangle masks 10 1 (KeyTree.node .nil 5277848045539394330 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000187 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000188 : shiftRectangle masks 10 1 (KeyTree.node .nil 5277863741690922539 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000189 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000190 : shiftRectangle masks 10 1 (KeyTree.node .nil 5277864862861931034 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000192 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,true,true,true,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000193 : shiftRectangle masks 10 1 (KeyTree.node .nil 5338045002173013667 .nil) ((catalogue 1).subtree [])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.Stage10
