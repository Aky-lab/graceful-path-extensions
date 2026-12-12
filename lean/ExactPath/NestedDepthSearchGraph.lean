import ExactPath.NestedDepthSearchComplete
import ExactPath.FiniteReportSourceSoundness

namespace ExactPath.NestedDepth
open FiniteReport
set_option maxHeartbeats 0

/-- Extend actual named vertex ranks only for a total function used by the
search proof. All search indices are proved in bounds. -/
def sourceRanks {n : Nat} {es : DepthOrder}
    (f : GracefulLabeling (sourceGraph (n+1) es) n) (u : Nat) : Nat :=
  if h : u<n+1 then (f.label ⟨u,h⟩).val else 0

theorem sourceRanks_bounded {n es} (f : GracefulLabeling (sourceGraph (n+1) es) n) :
    ∀u,u<n+1 → sourceRanks f u<n+1 := by
  intro u hu
  simpa only [sourceRanks,dif_pos hu] using (f.label ⟨u,hu⟩).isLt

theorem sourceRanks_injective {n es} (f : GracefulLabeling (sourceGraph (n+1) es) n) :
    BoundedInjective (n+1) (sourceRanks f) := by
  intro u v hu hv h
  simp only [sourceRanks,dif_pos hu,dif_pos hv] at h
  exact congrArg Fin.val (f.label.injective (Fin.ext h))

theorem sourceRanks_lengths {n es} (f : GracefulLabeling (sourceGraph (n+1) es) n) :
    HasLengths (sourceRanks f) n es := by
  intro k hk hkn
  obtain ⟨e,he,_⟩ := f.unique_edge_length hk hkn
  have lift : ∀ q : Sym2 (Fin (n+1)), q∈(sourceGraph (n+1) es).edgeSet →
      edgeLength (fun x => (f.label x).val) q=k →
      ∃ p∈es,distance (sourceRanks f p.1) (sourceRanks f p.2)=k := by
    intro q
    refine Sym2.inductionOn q ?_
    intro x y hxy hlen
    change x≠y ∧ ((x.val,y.val)∈es ∨ (y.val,x.val)∈es) at hxy
    change Nat.dist (f.label x).val (f.label y).val=k at hlen
    rcases hxy.2 with h | h
    · refine ⟨(x.val,y.val),h,?_⟩
      simpa only [sourceRanks,dif_pos x.isLt,dif_pos y.isLt,distance_eq_dist] using hlen
    · refine ⟨(y.val,x.val),h,?_⟩
      simpa only [sourceRanks,dif_pos x.isLt,dif_pos y.isLt,distance_eq_dist] using
        ((Nat.dist_comm (f.label y).val (f.label x).val).trans hlen)
  exact lift e.val e.property he

/-- Every actual graceful labeling of the independently declared named source
graph occurs. This theorem does not assume the Boolean palette checker. -/
theorem source_labeling_occurs {n es}
    (hb : InBounds (n+1) es) (f : GracefulLabeling (sourceGraph (n+1) es) n) :
    (List.range (n+1)).map (sourceRanks f)∈search (n+1) n ⟨es,[]⟩ := by
  apply search_complete (sourceRanks_injective f) (sourceRanks_bounded f)
  · intro p hp; cases hp
  · exact hb
  · exact sourceRanks_lengths f

#print axioms source_labeling_occurs
end ExactPath.NestedDepth
