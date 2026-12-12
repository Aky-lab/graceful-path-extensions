import ExactPath.TipGapChecks

/-! The actual ten-vertex two-slot obstruction. The quantifiers below range
over all initial graph-level graceful labelings, not a supplied order list.
The finite computation is complete by `coreSearch_complete` and the proved
leaf-permutation reduction. -/
namespace ExactPath.TipGap
open RegularGap

/-- No choice of initial graceful order supports two successful successive
one-slot insertions at vertex 5 and then at the new vertex 10. -/
theorem ten_no_sequential (f : GracefulLabeling tenGraph 9)
    (h : Fin 11) (t : Fin 12)
    (F : GracefulLabeling oneGraph 10) (H : GracefulLabeling twoGraph 11)
    (firstLayout : ∀ v, (F.label v).val = oneRank f.label h v)
    (finalLayout : ∀ v, (H.label v).val =
      finalRank f.label (fun r => openRank t (openRank h r)) (openRank t h) t v) : False := by
  apply (labeling_obstructed f).1 h t
  exact ⟨first_nodup_of_graceful f.label h F firstLayout,
    final_nodup_of_graceful f.label _ _ _ H finalLayout⟩

/-- No initial graceful order permits a simultaneous insertion in adjacent
final ranks, with either orientation of the new two-vertex arm. -/
theorem ten_no_adjacent (f : GracefulLabeling tenGraph 9)
    (x y : Fin 12) (adjacent : Nat.dist x.val y.val = 1)
    (H : GracefulLabeling twoGraph 11)
    (layout : ∀ v, (H.label v).val = finalRank f.label (openTwo x y) x y v) : False := by
  have hn := final_nodup_of_graceful f.label _ _ _ H layout
  have hc := (labeling_obstructed f).2
  change Joint (coreOf f.label) x y at hn
  by_cases hxy : x.val < y.val
  · have heq : y.val = x.val + 1 := by simp only [Nat.dist] at adjacent; omega
    have hx : x.val < 11 := by have := y.isLt; omega
    exact (hc ⟨x.val,hx⟩).1 (by simpa only [heq] using hn)
  · have heq : x.val = y.val + 1 := by simp only [Nat.dist] at adjacent; omega
    have hy : y.val < 11 := by have := x.isLt; omega
    exact (hc ⟨y.val,hy⟩).2 (by simpa only [heq] using hn)

end ExactPath.TipGap
