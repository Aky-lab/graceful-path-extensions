import ExactPath.ComponentAbsorptionPatternMap

/-! # The exact surviving-edge pattern after bounded-coordinate absorption -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision ComponentQuotient
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (b : G.edgeSet → ℕ) (hG : G.IsTree) (M : Set G.edgeSet) (hb : ∀ e ∈ M,b e=0)

 theorem collapse_original_edge (e : Sym2 V) :
    ((e.map (Sum.inl : V → Vertex G b)).map
      (componentOf (Host G O b) (liftedCut G O b hG M))).map
      (collapseComponentEquiv G O b hG M hb)=e.map (componentOf G (originalCut G M)) := by
  induction e using Sym2.inductionOn with
  | _ x y => rfl

 theorem collapse_selected_edge (e : M) :
    (((liftedCutEquiv G O b hG M hb e).val).map
      (componentOf (Host G O b) (liftedCut G O b hG M))).map
      (collapseComponentEquiv G O b hG M hb)=e.val.val.map (componentOf G (originalCut G M)) := by
  rw [liftedCutEquiv_endpoints,collapse_original_edge]

/-- Absorbing fixed subdivisions leaves exactly the original remaining-edge
component quotient. This is an actual graph iso derived from surviving walks,
cut cardinalities, and original selected-edge endpoints. -/
noncomputable def collapseQuotientIso :
    quotient (Host G O b) (liftedCut G O b hG M) ≃g quotient G (originalCut G M) where
  toEquiv := collapseComponentEquiv G O b hG M hb
  map_rel_iff' := by
    intro c d
    change s(collapseComponentEquiv G O b hG M hb c,collapseComponentEquiv G O b hG M hb d) ∈
      (quotient G (originalCut G M)).edgeSet ↔
      s(c,d) ∈ (quotient (Host G O b) (liftedCut G O b hG M)).edgeSet
    rw [quotient_edgeSet G (originalCut G M) hG.isAcyclic (originalCut_subset G M),
      quotient_edgeSet (Host G O b) (liftedCut G O b hG M)
        (ComponentSubdivision.isTree G O b hG).isAcyclic (liftedCut_subset G O b hG M)]
    constructor
    · rintro ⟨e,⟨f,hf,rfl⟩,heq⟩
      refine ⟨(liftedCutEquiv G O b hG M hb ⟨f,hf⟩).val,
        (liftedCutEquiv G O b hG M hb ⟨f,hf⟩).property,?_⟩
      apply Sym2.map.injective (collapseComponentEquiv G O b hG M hb).injective
      rw [collapse_selected_edge]
      exact heq
    · rintro ⟨e,he,heq⟩
      obtain ⟨f,hf⟩ := (liftedCutEquiv G O b hG M hb).surjective ⟨e,he⟩
      have hf' : (liftedCutEquiv G O b hG M hb f).val=e := congrArg Subtype.val hf
      refine ⟨f.val.val,⟨f.val,f.property,rfl⟩,?_⟩
      have hm := congrArg (Sym2.map (collapseComponentEquiv G O b hG M hb)) heq
      rw [← hf',collapse_selected_edge] at hm
      exact hm

@[simp] theorem collapseQuotientIso_old (v : V) :
    collapseQuotientIso G O b hG M hb
      (componentOf (Host G O b) (liftedCut G O b hG M) (.inl v))=
        componentOf G (originalCut G M) v := rfl

/-- The quotient iso retains the selected original edge identity as well. -/
theorem collapseQuotientIso_edge (e : M) :
    (collapseQuotientIso G O b hG M hb).mapEdgeSet
      (selectedEdgeEquiv (Host G O b) (liftedCut G O b hG M)
        (ComponentSubdivision.isTree G O b hG).isAcyclic (liftedCut_subset G O b hG M)
        (liftedCutEquiv G O b hG M hb e))=
      selectedEdgeEquiv G (originalCut G M) hG.isAcyclic (originalCut_subset G M)
        (originalCutEquiv G M e) := by
  apply Subtype.ext
  exact collapse_selected_edge G O b hG M hb e

end ExactPath.ComponentAbsorption
