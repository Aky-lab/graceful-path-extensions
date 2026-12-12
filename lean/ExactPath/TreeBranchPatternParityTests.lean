import ExactPath.TreeBranchPatternGracefulQuotient
import ExactPath.TreeBranchPatternEvenTriple

namespace ExactPath.TreeBranchPattern

/-- Three even arms cannot conceal a perfect matching: the hub needs an odd arm. -/
example : ¬ Nonempty (ValleyPerfectPairing (starPathGraph (fun _ : Fin 3 => 6))) := by
  rintro ⟨P⟩
  obtain ⟨i,hi,_⟩ := star_matching_unique_odd (fun _ : Fin 3=>6) (fun _=>by change 0<6; decide) P
  norm_num at hi

/-- Two odd exteriors of the same marked path cannot both match its junction. -/
example : ¬ Nonempty (ValleyPerfectPairing
    (connectorGraph (SimpleGraph.pathGraph 13) (SimpleGraph.pathGraph 8)
      (7 : Fin 13) (3 : Fin 8) 2)) := by
  rintro ⟨P⟩
  have hh := matching_mark_parity P (connectorLeftPathEmbedding 13 (Fin 8) 2)
    (7 : Fin 13) (isMarkedPath_connector_left (SimpleGraph.pathGraph 8) 7 3 2)
  norm_num at hh

end ExactPath.TreeBranchPattern

#print axioms ExactPath.TreeBranchPattern.pairing_unique_boundary_parity
#print axioms ExactPath.TreeBranchPattern.matched_spider_balanced_alpha
#print axioms ExactPath.TreeBranchPattern.matched_connector_balanced_alpha
#print axioms ExactPath.TreeBranchPattern.small_leaf_balanced_alpha
#print axioms ExactPath.PacketContraction.Skeleton.small_leaf_balanced_alpha
#print axioms ExactPath.PacketContraction.Skeleton.five_junction_graceful
#print axioms ExactPath.TreeBranchPattern.matched_three_four_graceful
