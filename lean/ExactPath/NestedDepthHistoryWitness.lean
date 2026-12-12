import ExactPath.NestedDepthHistoryRecursion

/-! The report's seven-step witness starts at the actual named twelve-vertex
tree, not at an unrelated ranked fixture. -/
namespace ExactPath.NestedDepth
open FiniteReport
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def witnessParents : TipGap.Finite.ParentCode 11 := fun i =>
  ⟨([0,1,1,3,2,0,6,7,8,9,9].getD i.val 0)%12, Nat.mod_lt _ (by decide)⟩

private theorem witnessParents_good : TipGap.Finite.GoodParent witnessParents := by decide +kernel

private def namedTreeIso : sourceGraph 12 nestedWitnessTree ≃g
    TipGap.Finite.codeGraph witnessParents where
  toEquiv := Equiv.refl _
  map_rel_iff' := by decide +kernel

theorem nested_named_tree : (sourceGraph 12 nestedWitnessTree).IsTree :=
  namedTreeIso.isTree_iff.mpr (TipGap.Finite.codeGraph_isTree witnessParents_good)

private def witnessInverse : List ℕ := [9,7,0,3,5,2,4,1,6,8,11,10]
private theorem witness_bounds : ∀ e∈nestedWitnessTree,e.1<12 ∧ e.2<12 := by decide +kernel
private theorem witness_inverse : SourceInverse 11 nestedWitnessRanks witnessInverse := by decide +kernel
private theorem witness_normalized :
    sourceNormalize (sourceMapEdges 11 nestedWitnessRanks nestedWitnessTree)=nestedWitnessFixture.edges := by
  decide +kernel

/-- Literal old vertex identities receive precisely the stated rank vector. -/
noncomputable def nested_witness_iso : sourceGraph 12 nestedWitnessTree ≃g nestedWitnessFixture.graph :=
  sourceIsoOfCheck nestedWitnessFixture nestedWitness_valid nestedWitnessTree
    nestedWitnessRanks witnessInverse witness_bounds witness_inverse witness_normalized

theorem nested_witness_rank (v : Fin 12) :
    (nested_witness_iso v).val=nestedWitnessRanks.getD v.val 0 := by
  change sourceMapVal 11 nestedWitnessRanks v.val=nestedWitnessRanks.getD v.val 0
  have hb : nestedWitnessRanks.getD v.val 0<12 := by
    revert v
    decide +kernel
  simp only [sourceMapVal,Nat.mod_eq_of_lt v.isLt,Nat.mod_eq_of_lt hb]

/-- The first ranked graph in the history is the image of that named tree. -/
theorem nested_chain_head :
    sourceGraph 12 (nestedWitnessChain.headD [])=nestedWitnessFixture.graph := by
  have he : sourceNormalize (nestedWitnessChain.headD [])=nestedWitnessFixture.edges := by
    decide +kernel
  ext x y
  rw [GraphFixture.adj_iff_pair _ nestedWitness_valid]
  change (x≠y ∧ ((x.val,y.val)∈nestedWitnessChain.headD [] ∨ (y.val,x.val)∈nestedWitnessChain.headD [])) ↔ _
  have hp := sourceNormalize_pair (nestedWitnessChain.headD []) x.val y.val
  rw [he] at hp
  exact and_congr Iff.rfl hp.symm

/-- The concrete positive order has an actual seven-step inherited history,
and no longer history from that same order. -/
theorem nested_witness_actual_depth :
    ActualHistory 11 nestedWitnessEdges 7 ∧
      ∀ k, ActualHistory 11 nestedWitnessEdges k → k≤7 := by
  have hb : IntervalExperiment.Bounded 12 nestedWitnessEdges := by
    unfold IntervalExperiment.Bounded
    decide +kernel
  have hn : nestedWitnessEdges.Nodup := by decide +kernel
  have hl : nestedWitnessEdges.length=11 := by decide +kernel
  simpa only [nestedWitness_depth_seven] using
    deletionDepth_actual_max hb hn hl (by decide)

/-- The ranked starting graph is genuinely a tree on the same twelve vertices. -/
theorem nested_witness_ranked_tree : (sourceGraph 12 nestedWitnessEdges).IsTree := by
  have he : sourceNormalize nestedWitnessEdges=nestedWitnessFixture.edges := by decide +kernel
  have hg : sourceGraph 12 nestedWitnessEdges=nestedWitnessFixture.graph := by
    ext x y
    rw [GraphFixture.adj_iff_pair _ nestedWitness_valid]
    change (x≠y ∧ ((x.val,y.val)∈nestedWitnessEdges ∨ (y.val,x.val)∈nestedWitnessEdges)) ↔ _
    have hp := sourceNormalize_pair nestedWitnessEdges x.val y.val
    rw [he] at hp
    exact and_congr Iff.rfl hp.symm
  rw [hg]
  exact nested_witness_iso.isTree_iff.mp nested_named_tree

end ExactPath.NestedDepth
