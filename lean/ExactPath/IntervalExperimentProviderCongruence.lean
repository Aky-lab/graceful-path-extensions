import ExactPath.IntervalExperimentFastKernel
import ExactPath.IntervalExperimentBitsetTransforms

/-! Generic provider congruence. These lemmas make no soundness, completeness,
    enumeration, or order-specific claim. -/
namespace ExactPath.IntervalExperiment.Kernel

set_option Elab.async false

/-- A witness check consults its catalogue only at positive parts smaller than
`n`. An invalid size fails independently of the catalogue. -/
theorem fastWitnessCheck_congr_lt (C D : Nat → KeyTree) (n code : Nat)
    (cached : CachedJoinWitness) (h : ∀ j, j < n → C j = D j) :
    fastWitnessCheck C n code cached = fastWitnessCheck D n code cached := by
  by_cases hs : 0 < cached.joinWitness.size ∧ cached.joinWitness.size < n
  · have ho : n - cached.joinWitness.size < n :=
      Nat.sub_lt_of_pos_le hs.1 (Nat.le_of_lt hs.2)
    simp only [fastWitnessCheck, h _ ho, h _ hs.2]
  · simp [fastWitnessCheck, hs]

/-- Catalogue prefix equality transports every node of a witness tree. -/
theorem FastWitnessTree.checkAll_congr_lt (C D : Nat → KeyTree) (n : Nat)
    (t : FastWitnessTree) (h : ∀ j, j < n → C j = D j) :
    t.checkAll C n = t.checkAll D n := by
  induction t with
  | nil => rfl
  | node l code w r ihl ihr =>
      simp only [FastWitnessTree.checkAll, ihl, ihr,
        fastWitnessCheck_congr_lt C D n code w h]

/-- A shift rectangle consults its mask provider only at its target order. -/
theorem shiftRectangle_congr_at (M N : Nat → KeyTree) (n size : Nat)
    (outer inner : KeyTree) (h : M n = N n) :
    shiftRectangle M n size outer inner = shiftRectangle N n size outer inner := by
  simp only [shiftRectangle, h]

end ExactPath.IntervalExperiment.Kernel
