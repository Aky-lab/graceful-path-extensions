import ExactPath.ValleyTrunkEdgeBounds
import ExactPath.ValleyTransferMargin

namespace ExactPath.ValleyPattern
universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

/-- Convert bounded physical edge guards directly to the exact half-width
slack guards used by the robust valley theorem. The terminal half-width is
the actual final arm, used numerically only. -/
theorem sourceTrunkLengths_half_guards (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off) (C : ℕ)
    (hg : ∀ a, side a ≤ length (armLeftEdge G P hT hlen hl hr a)+C ∧
      side a ≤ length (armRightEdge G P hT hlen hl hr a)+C) :
    let D := sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne
    let arms := orderedSourceArms G P hT hlen hl hr hdeg
    let hn := orderedSourceArms_ne_nil G P hT hlen hl hr hdeg hne
    TrunkHalfSlackGuards C D.steps ∧ D.firstSide/2 ≤ (D.left+1)/2+C ∧
      side (arms.getLast hn)/2 ≤ (D.right+1)/2+C := by
  obtain ⟨hleft,hright,hsteps⟩ := sourceTrunkLengths_edge_guards
    G P hT hlen hl hr hdeg length hp side hs hne C hg
  refine ⟨?_,by omega,by omega⟩
  intro s hs'
  have hh := hsteps s hs'
  exact Or.inr (by omega)

end ExactPath.ValleyPattern
