import ExactPath.ValleyTrunkCoordinates
import ExactPath.ValleyPatternRetainedOrder

/-! # Canonical actual arm enumeration and contraction valley transport -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
variable (hl : G.degree P.left = 1) (hr : G.degree P.right = 1) (hdeg : ∀ x, G.degree x ≤ 3)
attribute [local instance] Classical.propDecidable

noncomputable def canonicalArms : List P.Off :=
  List.ofFn (orderedArmEquiv G P hT hlen hl hr hdeg)

 theorem canonicalArms_complete (v : P.Off) : v ∈ canonicalArms G P hT hlen hl hr hdeg := by
  obtain ⟨i,rfl⟩ := (orderedArmEquiv G P hT hlen hl hr hdeg).surjective v
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

 theorem canonicalArms_ordered :
    (canonicalArms G P hT hlen hl hr hdeg).Pairwise
      (fun v w => (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val) := by
  rw [canonicalArms,List.pairwise_ofFn]
  intro i j hij
  simp only [orderedArmEquiv_attachment]
  exact (orderedArmSite G P hT).strictMono hij

/-- A full strictly ordered actual arm list is uniquely determined by the
source spine; no arbitrary enumeration enters the valley condition. -/
theorem canonicalArms_unique (arms : List P.Off) (full : ∀ v, v ∈ arms)
    (ordered : arms.Pairwise
      (fun v w => (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val)) :
    arms = canonicalArms G P hT hlen hl hr hdeg := by
  let rel := fun v w : P.Off => (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val
  letI : Std.Antisymm rel := ⟨fun a b hab hba => (Nat.lt_asymm hab hba).elim⟩
  letI : Std.Irrefl rel := ⟨fun a => Nat.lt_irrefl _⟩
  exact ordered.eq_of_mem_iff (canonicalArms_ordered G P hT hlen hl hr hdeg)
    (fun v => ⟨fun _ => canonicalArms_complete G P hT hlen hl hr hdeg v,fun _ => full v⟩)

variable (K : Set (Sym2 V)) (hK : K ⊆ G.edgeSet) [Fintype (Component G K)]
variable (keep : ∀ v : P.Off, s(v.val,P.attachment G v) ∈ K →
  ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K)
variable (qlen : 0 < (contractedSpine G P K hT hK).walk.length)
variable (ql : (quotient G K).degree (contractedSpine G P K hT hK).left = 1)
variable (qr : (quotient G K).degree (contractedSpine G P K hT hK).right = 1)
variable (qd : ∀ x, (quotient G K).degree x ≤ 3)
include keep

/-- The canonical quotient arm list is exactly the source canonical list with
contracted arms removed, using actual quotient vertex identities. -/
theorem retained_canonicalArms :
    retainedArms G P K hT hK (canonicalArms G P hT hlen hl hr hdeg) =
      canonicalArms (quotient G K) (contractedSpine G P K hT hK)
        (quotient_isTree G K hT hK) qlen ql qr qd := by
  apply canonicalArms_unique
  · exact retainedArms_complete G P K hT hK _ (canonicalArms_complete G P hT hlen hl hr hdeg)
  · exact retainedArms_ordered G P K hT hK _ (canonicalArms_ordered G P hT hlen hl hr hdeg) keep

/-- Valley lengths hold in the canonical geometric order of the actual
contracted spine, not merely in some enumeration of its surviving arms. -/
theorem contracted_canonical_valley (weight : Sym2 V → ℝ)
    (hv : RealValleyList ((canonicalArms G P hT hlen hl hr hdeg).map
      (fun v => weight s(v.val,P.attachment G v)))) :
    RealValleyList ((canonicalArms (quotient G K) (contractedSpine G P K hT hK)
      (quotient_isTree G K hT hK) qlen ql qr qd).map (fun c =>
        quotientRawWeight G K hT.isAcyclic hK weight
          s(c.val,(contractedSpine G P K hT hK).attachment (quotient G K) c))) := by
  rw [← retained_canonicalArms G P hT hlen hl hr hdeg K hK keep qlen ql qr qd]
  exact retainedArms_valley G P K hT hK _ weight hv

end ExactPath.ValleyPattern
