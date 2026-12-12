import ExactPath.TreeBranchPatternThreeFourQuotient

namespace ExactPath.TreeBranchPattern

example : (twoArmPathIso ![6,8] none).val=6 := rfl
example : (twoArmPathIso ![6,8] (some ⟨0,⟨5,by decide⟩⟩)).val=0 := rfl
example : (twoArmPathIso ![6,8] (some ⟨1,⟨7,by decide⟩⟩)).val=14 := rfl

end ExactPath.TreeBranchPattern

#print axioms ExactPath.PacketContraction.Skeleton.groupIso
#print axioms ExactPath.TreeBranchPattern.threeFourGroupEquiv
#print axioms ExactPath.TreeBranchPattern.twoArmPathIso
#print axioms ExactPath.TreeBranchPattern.centralThreeFourModelIso
#print axioms ExactPath.PacketContraction.treeQuotient_three_four_graceful
