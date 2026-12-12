import ExactPath.NestedDepthRebuiltVectorSemantics
import ExactPath.NestedDepthRebuiltSemanticsV2
import ExactPath.NestedDepthRebuiltUniqueness
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Elab Command
run_cmd do
  for name in [``ExactPath.NestedDepth.card_namedGood_of_census,
    ``ExactPath.NestedDepth.source_labeling_namedGood_of_census,
    ``ExactPath.NestedDepth.nested_namedGood_mem_search,
    ``ExactPath.NestedDepth.nested_mem_namedOrders_iff,
    ``ExactPath.NestedDepth.Reconstructed.actual_maximum_of_checked,
    ``ExactPath.NestedDepth.Reconstructed.inventoryOK_sound,
    ``ExactPath.NestedDepth.Reconstructed.source_labeling_in_search,
    ``ExactPath.NestedDepth.Reconstructed.nodup_of_key_inventory] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name}: {axioms}"
