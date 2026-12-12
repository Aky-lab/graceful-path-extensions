import ExactPath.TipGapJointTransport
import ExactPath.TipGapFiniteThreshold

namespace ExactPath.TipGap.Finite
open RegularGap
set_option maxHeartbeats 0
set_option Elab.async false

def irregularSevenCode : ParentCode 6 := ![0,1,2,0,4,0]
theorem irregularSeven_good : GoodParent irregularSevenCode := by decide +kernel
def irregularSevenRanks : Fin 7 → Fin 7 := ![0,6,1,2,3,5,4]
noncomputable def irregularSevenEquiv : Fin 7 ≃ Fin 7 :=
  Equiv.ofBijective irregularSevenRanks (by decide +kernel)

def irregularSevenEdges : Finset (Sym2 (Fin 7)) :=
  {s(1,2),s(3,5),s(0,3),s(0,4),s(1,6),s(0,6)}
def irregularSevenGraph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet (↑irregularSevenEdges)
instance : DecidableRel irregularSevenGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (s(x,y)∈irregularSevenEdges ∧ x≠y))

noncomputable def irregularSevenIso : codeGraph irregularSevenCode ≃g irregularSevenGraph :=
  { toEquiv := irregularSevenEquiv
    map_rel_iff' := by decide +kernel }

theorem irregularSeven_tree : irregularSevenGraph.IsTree :=
  irregularSevenIso.isTree_iff.mp (codeGraph_isTree irregularSeven_good)

theorem irregularSeven_gaps :
    ¬Regular irregularSevenGraph (fun v => v.val) 4 ∧
    ¬Regular irregularSevenGraph (fun v => v.val) 5 := by
  let a : irregularSevenGraph.edgeSet := ⟨s(0,3),by decide +kernel⟩
  let b : irregularSevenGraph.edgeSet := ⟨s(3,5),by decide +kernel⟩
  have hab : a≠b := by decide +kernel
  constructor
  · intro hh
    exact hab (hh (a₁ := a) (a₂ := b) (by decide +kernel))
  · intro hh
    exact hab (hh (a₁ := a) (a₂ := b) (by decide +kernel))

/-- The literal source graph, with identity predecessor ranks, admits simultaneous
insertion at final slots6,4 even though both projected old gaps4,5 are irregular. -/
theorem seven_vertex_irregular_gap_witness :
    irregularSevenGraph.IsTree ∧
    ∃ f : GracefulLabeling irregularSevenGraph 6,
      f.label=Equiv.refl (Fin 7) ∧ JointAt f 0 6 4 ∧
      ¬Regular irregularSevenGraph (fun v => (f.label v).val) 4 ∧
      ¬Regular irregularSevenGraph (fun v => (f.label v).val) 5 := by
  obtain ⟨f,hf⟩ := (codeLengths_iff_graceful irregularSeven_good irregularSevenEquiv).mp
    (by decide +kernel)
  obtain ⟨H,hH⟩ := (joint_iff_graceful irregularSeven_good 0 irregularSevenEquiv 6 4
    (by decide)).mp (by decide +kernel)
  have hj : JointAt f 0 6 4 := encoded_joint_literal irregularSeven_good 0 f 6 4 H
    (by simpa only [hf] using hH)
  let F := f.pullback irregularSevenIso.symm
  have hF : F.label=Equiv.refl (Fin 7) := by
    apply Equiv.ext
    intro v
    change f.label (irregularSevenIso.symm v)=v
    rw [hf]
    exact irregularSevenIso.apply_symm_apply v
  refine ⟨irregularSeven_tree,F,hF,?_,?_,?_⟩
  · exact hj.transport f irregularSevenIso 0 6 4
  · simpa only [hF,Equiv.refl_apply] using irregularSeven_gaps.1
  · simpa only [hF,Equiv.refl_apply] using irregularSeven_gaps.2

end ExactPath.TipGap.Finite
