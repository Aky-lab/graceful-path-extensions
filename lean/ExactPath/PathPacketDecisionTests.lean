import ExactPath.PathPacketEventualDecision

namespace ExactPath.QuotientPacket.DecisionTests

def oneEncoding : RootedEdgeEncoding (⊥ : SimpleGraph PUnit) PUnit.unit where
  parent := fun _ => PUnit.unit
  rank := fun _ => 0
  rank_injective := fun _ _ _ => Subsingleton.elim _ _
  root_rank := rfl
  parent_root := rfl
  parent_lt i hi := False.elim (hi (Subsingleton.elim _ _))
  adj_iff i j := by cases i; cases j; simp

def oneScheme : PathPacketScheme oneEncoding where
  order _ := 2
  order_ge_two _ := by decide
  firstLow _ := true
  entry _ := false
  exitPort _ _ := false
  start _ _ := 0
  vacancy _ _ := 0
  forward _ _ := true

example : oneScheme.decideFeasible=true := by decide
example : oneScheme.coordinateExec 7 PUnit.unit=7 := by decide

def twoEncoding : RootedEdgeEncoding (SimpleGraph.pathGraph 2) (0 : Fin 2) where
  parent := fun _ => 0
  rank := Fin.val
  rank_injective := Fin.val_injective
  root_rank := rfl
  parent_root := rfl
  parent_lt i hi := by fin_cases i <;> simp_all
  adj_iff i j := by simp only [SimpleGraph.pathGraph_adj]; omega

def blockedScheme : PathPacketScheme twoEncoding where
  order _ := 2
  order_ge_two _ := by decide
  firstLow _ := true
  entry _ := false
  exitPort _ _ := false
  start _ _ := 0
  vacancy _ _ := 100
  forward _ _ := true

example : blockedScheme.decideFeasible=false := by decide
example : blockedScheme.coordinateExec 0 (1 : Fin 2)=100 := by decide

def oneFamily : AffinePathFamily oneEncoding where
  scheme a := { oneScheme with order := fun _ => 2*a+2, order_ge_two := fun _ => by omega }
  threshold := 0
  widthOffset _ := 1
  shiftSlope i hi := False.elim (hi (Subsingleton.elim _ _))
  shiftOffset i hi := False.elim (hi (Subsingleton.elim _ _))
  preserve i hi := False.elim (hi (Subsingleton.elim _ _))
  odd _ := false
  width_eq a _ i := by change (((2*a+2+1)/2:ℕ):ℤ)=(a:ℤ)+1; omega
  shift_eq a ha i hi := False.elim (hi (Subsingleton.elim _ _))
  preserve_iff a ha i hi := False.elim (hi (Subsingleton.elim _ _))
  odd_iff a _ i := by change (2*a+2)%2=1 ↔ false=true; simp only [Bool.false_eq_true,iff_false]; omega

example : oneFamily.decideEventual [PUnit.unit]=true := by decide
example : oneFamily.decideEventual [PUnit.unit,PUnit.unit]=true := by decide

end ExactPath.QuotientPacket.DecisionTests
