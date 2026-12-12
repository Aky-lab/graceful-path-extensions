import ExactPath.TipGapSeparationBound

namespace ExactPath.TipGap.Finite

/-- For adjacent simultaneous insertion, the unique possible projected old
gap is the cut immediately after the smaller endpoint of the old length-one edge. -/
theorem adjacent_unique_original_gap {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (hn : 1≤n) (r : V) (x y : Fin (n+3))
    (h : JointAt f r x y) (hxy : Nat.dist x.val y.val=1) :
    min x.val y.val=edgeLowAt f 1+1 := by
  have hh := joint_lower_slot_interval f r x y h (by omega) (by omega)
  rw [hxy] at hh
  simp only [slotInterval,Finset.mem_Icc] at hh
  omega

end ExactPath.TipGap.Finite
