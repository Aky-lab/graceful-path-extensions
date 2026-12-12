import ExactPath.NestedDepthSearchData

namespace ExactPath.NestedDepth.Reconstructed
open ExactPath.NestedDepth ExactPath.FiniteReport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def inventoryOK (r : List Nat) : Bool :=
  let es := canonicalRankEdges nestedWitnessTree r
  decide (es.length = 11) && decide es.Nodup &&
    es.all (fun e => decide (e.1 < e.2 ∧ e.2 < 12))

end ExactPath.NestedDepth.Reconstructed
