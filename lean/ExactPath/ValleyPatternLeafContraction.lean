import ExactPath.ValleyPatternNormalize
import ExactPath.ValleyPatternSubcubicContraction

/-! # Actual leaf endpoints survive a nonempty guarded contraction -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G)

 theorem right_degree_eq_one (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hend : ∀ v : P.Off, P.attachment G v ≠ P.right) : G.degree P.right = 1 := by
  apply left_degree_eq_one G (reverseSpine G P) hT (by simpa [reverseSpine] using hlen)
  intro w hw
  obtain ⟨v,_,ha⟩ := reverse_pendants_inherited G P w
  exact hend v (ha.trans hw)

/-- If a graph has an edge and no pendant attaches at the first endpoint,
its displayed spine cannot have collapsed to a point. -/
theorem spine_positive_of_edge (edge : ∃ a b, G.Adj a b)
    (hend : ∀ v : P.Off, P.attachment G v ≠ P.left) : 0 < P.walk.length := by
  by_contra hn
  have hz : P.walk.length = 0 := by omega
  have hs : ∀ x ∈ P.walk.support, x = P.left := by
    intro x hx
    obtain ⟨i,hi,hil⟩ := P.walk.mem_support_iff_exists_getVert.mp hx
    have hi0 : i = 0 := by omega
    simpa [hi0] using hi.symm
  have hall : ∀ x : V, x = P.left := by
    intro x
    by_cases hx : x ∈ P.walk.support
    · exact hs x hx
    · let v : P.Off := ⟨x,hx⟩
      exact (hend v (hs _ (P.attachment_mem G v))).elim
  obtain ⟨a,b,hab⟩ := edge
  exact hab.ne ((hall a).trans (hall b).symm)

variable (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)
variable [Fintype (Component G K)]
attribute [local instance] Classical.propDecidable

/-- The original displayed leaf-to-leaf spine contracts to another actual
leaf-to-leaf spine, provided some edge survives and retained arms keep guards. -/
theorem guarded_quotient_leaf_spine (hne : K.Nonempty) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (guards : ∀ v : P.Off, s(v.val,P.attachment G v) ∈ K →
      ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K) :
    0 < (contractedSpine G P K hT hK).walk.length ∧
    (quotient G K).degree (contractedSpine G P K hT hK).left = 1 ∧
    (quotient G K).degree (contractedSpine G P K hT hK).right = 1 := by
  have he : ∃ a b, (quotient G K).Adj a b := by
    obtain ⟨e,he⟩ := hne
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨componentOf G K x,componentOf G K y,
        quotient_adj_of_selected G K hT.isAcyclic hK he⟩
  have hends := guarded_quotient_ends G P K hT hK hlen hl hr guards
  have hp := spine_positive_of_edge (quotient G K) (contractedSpine G P K hT hK) he
    (fun v => (hends v).1)
  exact ⟨hp,left_degree_eq_one (quotient G K) (contractedSpine G P K hT hK)
    (quotient_isTree G K hT hK) hp (fun v => (hends v).1),
    right_degree_eq_one (quotient G K) (contractedSpine G P K hT hK)
      (quotient_isTree G K hT hK) hp (fun v => (hends v).2)⟩

end ExactPath.ValleyPattern
