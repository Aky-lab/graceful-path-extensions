import ExactPath.ComponentAbsorptionSites
import ExactPath.ComponentSubdivisionIdentity

/-! # Exact selected-edge cuts on an absorbed host -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (b : G.edgeSet → ℕ) (hG : G.IsTree) (M : Set G.edgeSet)

/-- The actual unordered edges of the fixed host carrying selected original
site names. This cut is extracted from proved segment identities. -/
def liftedCut : Set (Sym2 (Vertex G b)) :=
  Subtype.val '' remainingSites G O b hG M

 theorem liftedCut_subset : liftedCut G O b hG M ⊆ (Host G O b).edgeSet := by
  rintro e ⟨f,_,rfl⟩
  exact f.property

/-- Selected original edges are in bijection with the actual selected edges
on the fixed host, when their fixed interior counts vanish. -/
noncomputable def liftedCutEquiv (hb : ∀ e ∈ M,b e=0) : M ≃ liftedCut G O b hG M :=
  (remainingSiteEquiv G O b hG M hb).symm.trans
    (Equiv.Set.image Subtype.val (remainingSites G O b hG M) Subtype.val_injective)

 theorem liftedCut_card (hb : ∀ e ∈ M,b e=0) :
    Nat.card (liftedCut G O b hG M)=Nat.card M :=
  Nat.card_congr (liftedCutEquiv G O b hG M hb).symm

/-- A remaining site's actual host edge has exactly its two original
endpoints, with no new fixed interiors at that site. -/
theorem liftedCutEquiv_endpoints (hb : ∀ e ∈ M,b e=0) (e : M) :
    (liftedCutEquiv G O b hG M hb e).val=e.val.val.map (Sum.inl : V → Vertex G b) := by
  change (tokenEdge G O b ⟨e.val,⟨0,Nat.succ_pos _⟩⟩).val = _
  rw [← O.endpoints e.val,Sym2.map_mk]
  simp [tokenEdge,tokenLeft,tokenRight,hb e.val e.property]

/-- The selected host edge retains its exact original edge and first-segment
identity, independently of any quotient rooting. -/
theorem liftedCutEquiv_origin (hb : ∀ e ∈ M,b e=0) (e : M) :
    origin G O b hG ⟨(liftedCutEquiv G O b hG M hb e).val,
      liftedCut_subset G O b hG M (liftedCutEquiv G O b hG M hb e).property⟩ =
      ⟨e.val,⟨0,Nat.succ_pos _⟩⟩ :=
  origin_tokenEdge G O b hG _

 theorem liftedCut_nonempty (hb : ∀ e ∈ M,b e=0) (hM : M.Nonempty) :
    (liftedCut G O b hG M).Nonempty := by
  obtain ⟨e,he⟩ := hM
  exact ⟨_,(liftedCutEquiv G O b hG M hb ⟨e,he⟩).property⟩

end ExactPath.ComponentAbsorption
