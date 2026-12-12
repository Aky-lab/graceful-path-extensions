import ExactPath.ValleyTrunkParity

namespace ExactPath.ValleyPattern
universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

include hlen hl hr in
/-- Every actual junction is before the final edge, so the central odd edge
cannot enter a left exterior or an interjunction trunk length. -/
theorem physicalArmSite_even (length : Fin P.walk.length → ℕ)
    (he : ∀ e, e.val+1<P.walk.length → length e%2=0) (a : P.Off) :
    physicalArmSite G P hT length a%2=0 :=
  intervalLength_even_before_last length he
    (attachmentIndex_interior G P hT hlen hl hr a).2

/-- The concrete data computed from actual source coordinates has precisely
the parity required by the balanced quotient theorem. -/
theorem sourceTrunkLengths_parity (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off)
    (he : ∀ e, e.val+1<P.walk.length → length e%2=0)
    (ho : length ⟨P.walk.length-1,by omega⟩%2=1)
    (hseven : ∀ a, side a%2=0) :
    let D := sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne
    D.left%2=0 ∧ D.firstSide%2=0 ∧ D.right%2=1 ∧
      ∀ s∈D.steps, s.trunkLength%2=0 ∧ s.sideLength%2=0 := by
  have ht := intervalLength_total_odd hlen length he ho
  have hev : ∀ a, physicalArmSite G P hT length a%2=0 ∧ side a%2=0 :=
    fun a => ⟨physicalArmSite_even G P hT hlen hl hr length he a,hseven a⟩
  unfold sourceTrunkLengths
  exact orderedTrunkLengths_parity _ _ _ _ _ _ _ _ _ ht hev

end ExactPath.ValleyPattern
