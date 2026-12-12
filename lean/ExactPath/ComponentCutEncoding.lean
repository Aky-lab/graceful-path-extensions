import ExactPath.ComponentSubdivisionCut

/-! # Actual component cuts retaining a prescribed valid quotient encoding -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))

/-- Compute the original bridge ports and selected-edge correspondence for
the given actual quotient encoding. In particular, a topology-selected root
and its exact tree encoding are preserved literally. -/
noncomputable def Cut.ofEncoding (hG : G.IsAcyclic) (hF : F⊆G.edgeSet)
    (r : Component G F) (E : RootedEdgeEncoding (quotient G F) r) : Cut G F := by
  classical
  let hp := QuotientPacket.exists_rooted_ports E (ports G F hG hF)
  let entry := Classical.choose hp
  let exitPort := Classical.choose (Classical.choose_spec hp)
  have hports := Classical.choose_spec (Classical.choose_spec hp)
  refine ⟨r,E,E.edgeEquiv.trans (selectedEdgeEquiv G F hG hF).symm,
    (fun e => exitPort e.val e.property),(fun e => entry e.val e.property),?_⟩
  intro e
  have hh := congrArg (Sym2.map (vertexEquiv G F)) (hports e)
  rw [ports_original_endpoints] at hh
  exact hh.symm

@[simp] theorem Cut.ofEncoding_root (hG : G.IsAcyclic) (hF : F⊆G.edgeSet)
    (r : Component G F) (E : RootedEdgeEncoding (quotient G F) r) :
    (Cut.ofEncoding G F hG hF r E).root=r := rfl

@[simp] theorem Cut.ofEncoding_encoding (hG : G.IsAcyclic) (hF : F⊆G.edgeSet)
    (r : Component G F) (E : RootedEdgeEncoding (quotient G F) r) :
    (Cut.ofEncoding G F hG hF r E).encoding=E := rfl

end ExactPath.ComponentSubdivision
