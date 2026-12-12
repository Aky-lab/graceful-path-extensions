import ExactPath.ValleyPatternSourceGuards
import Mathlib.Data.Finset.Sort

/-! Exact ordered junction coordinates extracted from an actual source spine. -/
namespace ExactPath.ValleyPattern
universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G)

/-- Distinct actual side leaves attach at distinct spine coordinates. -/
theorem attachmentIndex_injective (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3) :
    Function.Injective (P.attachmentIndex G hT) := by
  intro v w h
  apply source_attachment_injective G P hT hlen hl hr hdeg
  simpa only [P.getVert_attachmentIndex] using congrArg (fun i => P.walk.getVert i.val) h

/-- Every actual junction is strictly inside the leaf-to-leaf spine. -/
theorem attachmentIndex_interior (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1) (v : P.Off) :
    0 < (P.attachmentIndex G hT v).val ∧
      (P.attachmentIndex G hT v).val < P.walk.length := by
  have hi := (P.attachmentIndex G hT v).isLt
  constructor
  · by_contra hn
    have hz : (P.attachmentIndex G hT v).val = 0 := by omega
    have hv := P.getVert_attachmentIndex G hT v
    rw [hz, SimpleGraph.Walk.getVert_zero] at hv
    exact attachment_ne_left G P hlen hl v hv.symm
  · by_contra hn
    have hz : (P.attachmentIndex G hT v).val = P.walk.length := by omega
    have hv := P.getVert_attachmentIndex G hT v
    rw [hz, SimpleGraph.Walk.getVert_length] at hv
    exact attachment_ne_right G P hlen hr v hv.symm

/-- Exactly the occupied junction positions; no spare or repeated positions. -/
noncomputable def armSites (hT : G.IsTree) : Finset (Fin (P.walk.length+1)) := by
  classical
  exact Finset.univ.image (P.attachmentIndex G hT)

@[simp] theorem mem_armSites (hT : G.IsTree) (i : Fin (P.walk.length+1)) :
    i ∈ armSites G P hT ↔ ∃ v : P.Off, P.attachmentIndex G hT v = i := by
  classical
  simp [armSites]

/-- The canonical increasing enumeration of the actual junction positions. -/
noncomputable def orderedArmSite (hT : G.IsTree) :
    Fin (armSites G P hT).card ↪o Fin (P.walk.length+1) :=
  (armSites G P hT).orderEmbOfFin rfl

theorem orderedArmSite_interior (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (i : Fin (armSites G P hT).card) :
    0 < (orderedArmSite G P hT i).val ∧
      (orderedArmSite G P hT i).val < P.walk.length := by
  obtain ⟨v,hv⟩ := (mem_armSites G P hT _).mp
    ((armSites G P hT).orderEmbOfFin_mem rfl i)
  change 0 < ((armSites G P hT).orderEmbOfFin rfl i).val ∧ ((armSites G P hT).orderEmbOfFin rfl i).val < P.walk.length
  rw [← hv]
  exact attachmentIndex_interior G P hT hlen hl hr v

/-- The source leaves correspond bijectively to the occupied junction sites. -/
noncomputable def armSiteEquiv (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3) : P.Off ≃ {i // i ∈ armSites G P hT} :=
  Equiv.ofBijective
    (fun v => ⟨P.attachmentIndex G hT v, (mem_armSites G P hT _).mpr ⟨v,rfl⟩⟩)
    ⟨fun _ _ h => attachmentIndex_injective G P hT hlen hl hr hdeg (congrArg Subtype.val h),
     fun i => by
       obtain ⟨v,hv⟩ := (mem_armSites G P hT i.val).mp i.property
       exact ⟨v,Subtype.ext hv⟩⟩

/-- The actual pendant leaf at each sorted junction. -/
noncomputable def orderedArmEquiv (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3) : Fin (armSites G P hT).card ≃ P.Off :=
  ((armSites G P hT).orderIsoOfFin rfl).toEquiv.trans
    (armSiteEquiv G P hT hlen hl hr hdeg).symm

@[simp] theorem orderedArmEquiv_attachment (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3) (i : Fin (armSites G P hT).card) :
    P.attachmentIndex G hT (orderedArmEquiv G P hT hlen hl hr hdeg i) =
      orderedArmSite G P hT i := by
  exact congrArg Subtype.val ((armSiteEquiv G P hT hlen hl hr hdeg).apply_symm_apply
    ((armSites G P hT).orderIsoOfFin rfl i))

/-- The ordering has exactly one entry for each original side leaf. -/
theorem armSites_card (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3) :
    (armSites G P hT).card = Fintype.card P.Off := by
  classical
  exact (Fintype.card_fin _).symm.trans
    (Fintype.card_congr (orderedArmEquiv G P hT hlen hl hr hdeg))

end ExactPath.ValleyPattern
