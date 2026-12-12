import ExactPath.ValleyPatternDegrees
import ExactPath.ValleyPatternGuardContraction

/-! # Subcubic caterpillar structure survives guarded contraction -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)
include hT hK

/-- The actual quotient remains subcubic. The only retention condition is the
source's combinatorial guard consequence at each surviving side arm. -/
theorem guarded_quotient_subcubic (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3)
    (guards : ∀ v : P.Off, s(v.val,P.attachment G v) ∈ K →
      ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K)
    (c : Component G K) : Nat.card ((quotient G K).neighborSet c) ≤ 3 := by
  classical
  letI : Fintype (Component G K) := Fintype.ofFinite _
  have hi := source_attachment_injective G P hT hlen hl hr hdeg
  have hq := contracted_attachment_injective G P K hT hK hi guards
  have hd := degree_le_three_of_attachment_injective (quotient G K)
    (contractedSpine G P K hT hK) (quotient_isTree G K hT hK) hq c
  simpa only [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card] using hd

/-- Both actual quotient spine ends are still free of pendant attachments. -/
theorem guarded_quotient_ends (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (guards : ∀ v : P.Off, s(v.val,P.attachment G v) ∈ K →
      ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K)
    (c : (contractedSpine G P K hT hK).Off) :
    (contractedSpine G P K hT hK).attachment (quotient G K) c ≠ componentOf G K P.left ∧
    (contractedSpine G P K hT hK).attachment (quotient G K) c ≠ componentOf G K P.right :=
  ⟨contracted_endpoint_not_attachment G P K hT hK P.left
      (attachment_ne_left G P hlen hl) guards c,
    contracted_endpoint_not_attachment G P K hT hK P.right
      (attachment_ne_right G P hlen hr) guards c⟩

end ExactPath.ValleyPattern
