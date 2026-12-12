import ExactPath.ValleyTrunkOrdered
import ExactPath.ValleyTrunkLengths
import Mathlib.Data.List.OfFn

/-! Target trunk lengths and isomorphism computed from the actual source
spine, its actual side vertices, and positive physical edge lengths. -/
namespace ExactPath.ValleyPattern
universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

/-- Every actual side leaf, once, in its original spine order. -/
noncomputable def orderedSourceArms : List P.Off :=
  List.ofFn (orderedArmEquiv G P hT hlen hl hr hdeg)

theorem mem_orderedSourceArms (a : P.Off) :
    a ∈ orderedSourceArms G P hT hlen hl hr hdeg := by
  apply List.mem_ofFn.mpr
  exact ⟨(orderedArmEquiv G P hT hlen hl hr hdeg).symm a,
    (orderedArmEquiv G P hT hlen hl hr hdeg).apply_symm_apply a⟩

/-- The physical attachment position, counting every actual subdivided spine
edge between the original left leaf and this actual junction. -/
noncomputable def physicalArmSite (length : Fin P.walk.length → ℕ) (a : P.Off) : ℕ :=
  intervalLength length 0 (P.attachmentIndex G hT a).val

include hlen hl hr hdeg in
theorem physicalArmSite_injective (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) : Function.Injective (physicalArmSite G P hT length) := by
  exact (intervalLength_strictMono length hp).injective.comp
    (attachmentIndex_injective G P hT hlen hl hr hdeg)

include hlen hl hr in
theorem physicalArmSite_interior (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (a : P.Off) :
    0 < physicalArmSite G P hT length a ∧
      physicalArmSite G P hT length a < intervalLength length 0 P.walk.length := by
  have ha := attachmentIndex_interior G P hT hlen hl hr a
  constructor
  · exact intervalLength_positive length hp ha.1 (by have := (P.attachmentIndex G hT a).isLt; omega)
  · exact intervalLength_strictMono length hp
      (show P.attachmentIndex G hT a < (⟨P.walk.length,by omega⟩ : Fin (P.walk.length+1)) from ha.2)

theorem orderedSourceArms_physical_pairwise (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) :
    (orderedSourceArms G P hT hlen hl hr hdeg).Pairwise
      (fun a b => physicalArmSite G P hT length a < physicalArmSite G P hT length b) := by
  rw [orderedSourceArms,List.pairwise_ofFn]
  intro i j hij
  unfold physicalArmSite
  rw [orderedArmEquiv_attachment,orderedArmEquiv_attachment]
  exact intervalLength_strictMono length hp ((orderedArmSite G P hT).strictMono hij)

/-- Each difference used by the trunk constructor is exactly the sum of the
original physical spine-edge lengths in that interval. -/
theorem physicalArmSite_difference (length : Fin P.walk.length → ℕ) (a b : P.Off)
    (hab : P.attachmentIndex G hT a ≤ P.attachmentIndex G hT b) :
    physicalArmSite G P hT length b-physicalArmSite G P hT length a =
      intervalLength length (P.attachmentIndex G hT a).val
        (P.attachmentIndex G hT b).val :=
  (intervalLength_prefix_sub length hab).symm

/-- All trunk lengths and all side fibers are extracted from the source.
Nonemptiness means there is at least one actual off-spine arm. -/
noncomputable def sourceTrunkLengths (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off) :
    OrderedTrunkLengths (intervalLength length 0 P.walk.length)
      (physicalArmSite G P hT length) side := by
  let arms := orderedSourceArms G P hT hlen hl hr hdeg
  have hnonempty : arms ≠ [] := by
    intro h
    let a := Classical.choice hne
    have ha := mem_orderedSourceArms G P hT hlen hl hr hdeg a
    change a ∈ arms at ha
    rw [h] at ha
    exact List.not_mem_nil ha
  exact orderedTrunkLengths _ _ _ (arms.head hnonempty) arms.tail
    (fun b => by
      have hb := mem_orderedSourceArms G P hT hlen hl hr hdeg b
      change b ∈ arms at hb
      rw [← List.cons_head_tail hnonempty,List.mem_cons] at hb
      exact hb)
    (by rw [List.cons_head_tail]; exact orderedSourceArms_physical_pairwise G P hT hlen hl hr hdeg length hp)
    (physicalArmSite_interior G P hT hlen hl hr length hp) hs

/-- Fully computed coordinate-to-prescribed-trunk isomorphism, with no graph
representation, extra vertices, or isomorphism hypothesis supplied. -/
noncomputable def sourceTrunkIso (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off) :
    let D := sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne
    flatSpineGraph (intervalLength length 0 P.walk.length) P.Off
      (physicalArmSite G P hT length) side ≃g
      (attachExterior (prescribedTrunk
        (plantJunction (initialExterior D.left D.leftPositive) D.firstSide) D.steps)
          D.right D.rightPositive).graph :=
  (sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne).iso
    (physicalArmSite_injective G P hT hlen hl hr hdeg length hp)

end ExactPath.ValleyPattern
