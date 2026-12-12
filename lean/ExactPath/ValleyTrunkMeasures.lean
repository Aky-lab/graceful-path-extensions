import ExactPath.ValleyTrunkSourceParity
import ExactPath.ValleyTrunkPrefix

namespace ExactPath.ValleyPattern
universe u

/-- The computed side-length list preserves the actual source arm order. -/
theorem orderedTrunkSteps_sideLengths {A : Type u} (site side : A → ℕ)
    (previous : ℕ) (arms : List A)
    (hprev : ∀ a ∈ arms, previous < site a)
    (horder : arms.Pairwise (fun a b => site a < site b))
    (hside : ∀ a ∈ arms, 0 < side a) :
    (orderedTrunkSteps site side previous arms hprev horder hside).map
      TrunkArmStep.sideLength = arms.map side := by
  induction arms generalizing previous with
  | nil => rfl
  | cons a as ih =>
    simp only [orderedTrunkSteps,List.map_cons]
    rw [ih]

attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

/-- The target arms are exactly the actual physical pendant lengths in source
order, with no auxiliary terminal width appended as an extra graph arm. -/
theorem sourceTrunkLengths_armLengths (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off) :
    let D := sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne
    D.firstSide::D.steps.map TrunkArmStep.sideLength =
      (orderedSourceArms G P hT hlen hl hr hdeg).map side := by
  unfold sourceTrunkLengths
  simp only [orderedTrunkLengths,orderedTrunkSteps_sideLengths]
  rw [← List.map_cons,List.cons_head_tail]

/-- The numerical half-width list has precisely the same source ordering. -/
theorem sourceTrunkLengths_halfWidths (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off) :
    let D := sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne
    D.firstSide/2::D.steps.map (fun s => s.sideLength/2) =
      (orderedSourceArms G P hT hlen hl hr hdeg).map (fun a => side a/2) := by
  have h := congrArg (List.map (fun n : ℕ => n/2))
    (sourceTrunkLengths_armLengths G P hT hlen hl hr hdeg length hp side hs hne)
  simpa only [List.map_cons,List.map_map,Function.comp_def] using h

end ExactPath.ValleyPattern
