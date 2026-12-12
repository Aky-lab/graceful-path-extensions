import ExactPath.TipGapFiniteOrderEnumeration

namespace ExactPath.TipGap.Finite

/-- The six-vertex example, in the checker’s literal vertex numbering. -/
def sixCode : ParentCode 5 := ![0,0,0,1,4]
/-- The nine-vertex example, in the checker’s literal vertex numbering. -/
def nineCode : ParentCode 8 := ![0,0,0,0,1,1,5,6]

theorem sixCode_good : GoodParent sixCode := by decide
theorem nineCode_good : GoodParent nineCode := by decide
theorem sixCode_tree : (codeGraph sixCode).IsTree := codeGraph_isTree sixCode_good
theorem nineCode_tree : (codeGraph nineCode).IsTree := codeGraph_isTree nineCode_good

end ExactPath.TipGap.Finite
