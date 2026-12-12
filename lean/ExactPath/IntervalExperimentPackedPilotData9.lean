import ExactPath.IntervalExperimentPackedPilotData9_0000

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def tree9_lll : WitnessTree := .node tree9_llll 2973326482664061927 ⟨1,11280101403123900,0,⟨3,(2,3)⟩,false⟩ tree9_lllr
def tree9_llr : WitnessTree := .node tree9_llrl 4084668966783740101 ⟨1,15604330132912794,0,⟨4,(2,4)⟩,false⟩ tree9_llrr
def tree9_ll : WitnessTree := .node tree9_lll 4009159123423988626 ⟨1,10682398840030038,0,⟨1,(1,4)⟩,false⟩ tree9_llr
def tree9_lrl : WitnessTree := .node tree9_lrll 5199454517580920500 ⟨1,15295951224959335,0,⟨3,(3,6)⟩,false⟩ tree9_lrlr
def tree9_lrr : WitnessTree := .node tree9_lrrl 5277848045539394330 ⟨1,20536369083786479,0,⟨7,(2,7)⟩,false⟩ tree9_lrrr
def tree9_lr : WitnessTree := .node tree9_lrl 5269182503844814243 ⟨1,20502655639942298,0,⟨8,(0,8)⟩,false⟩ tree9_lrr
def tree9_l : WitnessTree := .node tree9_ll 5194268055045638819 ⟨1,15295951224959335,0,⟨2,(2,4)⟩,false⟩ tree9_lr
def tree9_rll : WitnessTree := .node tree9_rlll 6453425951893240517 ⟨1,20211155367747994,0,⟨3,(1,3)⟩,false⟩ tree9_rllr
def tree9_rlr : WitnessTree := .node tree9_rlrl 6463260744427421961 ⟨2,78721169265315,2,⟨5,(0,6)⟩,false⟩ tree9_rlrr
def tree9_rl : WitnessTree := .node tree9_rll 6462952422469427192 ⟨1,25147674795534319,0,⟨8,(0,8)⟩,false⟩ tree9_rlr
def tree9_rrl : WitnessTree := .node tree9_rrll 6541631779471665741 ⟨1,20536364721382127,0,⟨3,(3,6)⟩,false⟩ tree9_rrlr
def tree9_rrr : WitnessTree := .node tree9_rrrl 7722130452321624619 ⟨1,25130787621688525,0,⟨4,(4,7)⟩,false⟩ tree9_rrrr
def tree9_rr : WitnessTree := .node tree9_rrl 7712874188783357432 ⟨1,25111732351769805,0,⟨3,(1,3)⟩,false⟩ tree9_rrr
def tree9_r : WitnessTree := .node tree9_rl 6532699595405480781 ⟨1,20501604760988126,0,⟨2,(2,7)⟩,false⟩ tree9_rr
def tree9_root : WitnessTree := .node tree9_l 5347829272903465379 ⟨1,15856524291976534,0,⟨3,(3,7)⟩,false⟩ tree9_r
def family9 : WitnessTree := tree9_root

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
