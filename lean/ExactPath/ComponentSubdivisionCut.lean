import ExactPath.ComponentSubdivisionTree
import ExactPath.QuotientPacketPortMap

/-! # Internally derived major-edge rootings and original endpoint ports -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))

/-- Computed data of a major-edge cut. The construction `ofTree` derives every
field from the actual host tree and selected original edges. -/
structure Cut where
  root : Component G F
  encoding : RootedEdgeEncoding (quotient G F) root
  majorEquiv : {c : Component G F // c ≠ root} ≃ F
  parentPort : ∀ e : {c : Component G F // c ≠ root}, Fiber G F (encoding.parent e.val)
  childPort : ∀ e : {c : Component G F // c ≠ root}, Fiber G F e.val
  endpoints : ∀ e, s((parentPort e).val,(childPort e).val) = (majorEquiv e).val

noncomputable def Cut.ofTree [Finite V] (hG : G.IsTree) (hF : F ⊆ G.edgeSet) : Cut G F := by
  classical
  letI : Fintype (Component G F) := Fintype.ofFinite _
  let r := componentOf G F (Classical.choice hG.connected.nonempty)
  let E := (exists_rootedEdgeEncoding (quotient G F) r (quotient_isTree G F hG hF)).some
  let hp := QuotientPacket.exists_rooted_ports E (ports G F hG.isAcyclic hF)
  let entry := Classical.choose hp
  let exitPort := Classical.choose (Classical.choose_spec hp)
  have hports := Classical.choose_spec (Classical.choose_spec hp)
  refine ⟨r,E,E.edgeEquiv.trans (selectedEdgeEquiv G F hG.isAcyclic hF).symm,
    (fun e => exitPort e.val e.property),(fun e => entry e.val e.property),?_⟩
  intro e
  have hh := congrArg (Sym2.map (vertexEquiv G F)) (hports e)
  rw [ports_original_endpoints] at hh
  exact hh.symm

namespace Cut
variable {G F}
variable (P : Cut G F) (hF : F ⊆ G.edgeSet)
abbrev Major := {c : Component G F // c ≠ P.root}

def majorEdge (e : P.Major) : G.edgeSet := ⟨(P.majorEquiv e).val,hF (P.majorEquiv e).property⟩

 theorem majorEdge_injective : Function.Injective (P.majorEdge hF) := by
  intro e f h
  apply P.majorEquiv.injective
  exact Subtype.ext (congrArg (fun z : G.edgeSet => z.val) h)

noncomputable def orientation : Orientation G := by
  classical
  exact {
    left := fun e => if he : e.val ∈ F then
      (P.parentPort (P.majorEquiv.symm ⟨e.val,he⟩)).val else e.val.out.1
    right := fun e => if he : e.val ∈ F then
      (P.childPort (P.majorEquiv.symm ⟨e.val,he⟩)).val else e.val.out.2
    endpoints := fun e => by
      split_ifs with he
      · exact (P.endpoints _).trans (congrArg Subtype.val (P.majorEquiv.apply_symm_apply ⟨e.val,he⟩))
      · exact e.val.out_eq }

@[simp] theorem orientation_major_left (e : P.Major) :
    (P.orientation).left (P.majorEdge hF e) = (P.parentPort e).val := by
  classical
  simp only [orientation,majorEdge,dif_pos (P.majorEquiv e).property]
  change (P.parentPort (P.majorEquiv.symm (P.majorEquiv e))).val = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem orientation_major_right (e : P.Major) :
    (P.orientation).right (P.majorEdge hF e) = (P.childPort e).val := by
  classical
  simp only [orientation,majorEdge,dif_pos (P.majorEquiv e).property]
  change (P.childPort (P.majorEquiv.symm (P.majorEquiv e))).val = _
  rw [Equiv.symm_apply_apply]

end Cut
end ExactPath.ComponentSubdivision
