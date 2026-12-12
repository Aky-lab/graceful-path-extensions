import ExactPath.DecoratedContractionGraph

namespace ExactPath.DecoratedContraction
universe u v
variable {I : Type u} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i ≠ root})
    (unique : ∀ e : {i : I // i ≠ root}, e = central)
    (hc : E.parent central.val = root)
    (V : I → Type v) (G : ∀ i, SimpleGraph (V i))
    (parentPort : ∀ e : {i : I // i ≠ root}, V (E.parent e.val))
    (childPort : ∀ e : {i : I // i ≠ root}, V e.val)
    (length : {i : I // i ≠ root} → ℕ)

def singleConnectorMap : ((V root ⊕ V central.val) ⊕ Fin (length central)) → Vertex V length
  | .inl (.inl x) => .inl ⟨root,x⟩
  | .inl (.inr x) => .inl ⟨central.val,x⟩
  | .inr x => .inr ⟨central,x⟩

include unique in
theorem singleConnectorMap_bijective : Function.Bijective (singleConnectorMap central V length) := by
  constructor
  · intro x y h
    rcases x with (x|x)|x <;> rcases y with (y|y)|y <;>
      simp only [singleConnectorMap, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        Sigma.mk.inj_iff, heq_eq_eq, true_and] at h ⊢
    all_goals first | exact h | exact False.elim h | exact False.elim (central.property h.1.symm) | exact False.elim (central.property h.1)
  · intro x
    rcases x with ⟨i,x⟩ | ⟨e,x⟩
    · by_cases hi : i = root
      · subst i; exact ⟨.inl (.inl x),rfl⟩
      · have hi' : i = central.val := congrArg Subtype.val (unique ⟨i,hi⟩)
        subst i; exact ⟨.inl (.inr x),rfl⟩
    · obtain rfl := unique e
      exact ⟨.inr x,rfl⟩

omit [DecidableEq I] in
include unique in
private theorem single_exists (P : {i : I // i ≠ root} → Prop) :
    (∃ e, P e) ↔ P central := by
  constructor
  · rintro ⟨e,h⟩; simpa [unique e] using h
  · exact fun h => ⟨central,h⟩

include unique in
theorem singleConnectorMap_adj (x y : ((V root ⊕ V central.val) ⊕ Fin (length central))) :
    (graph E V G parentPort childPort length).Adj
      (singleConnectorMap central V length x) (singleConnectorMap central V length y) ↔
    (connectorGraph (G root) (G central.val) (hc ▸ parentPort central)
      (childPort central) (length central)).Adj x y := by
  have hp : (⟨E.parent central.val,parentPort central⟩ : Sigma V) =
      ⟨root,hc ▸ parentPort central⟩ := Sigma.ext hc (eqRec_heq hc (parentPort central)).symm
  have hn := central.property
  have hnr : root ≠ central.val := Ne.symm hn
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;>
    simp [singleConnectorMap, graph, connectorGraph, single_exists central unique,
      hp, hn, hnr, SimpleGraph.pathGraph_adj]

/-- The literal two-seed graph with its sole connector, at its original ports. -/
noncomputable def singleConnectorIso : graph E V G parentPort childPort length ≃g
    connectorGraph (G root) (G central.val) (hc ▸ parentPort central)
      (childPort central) (length central) :=
  (show connectorGraph (G root) (G central.val) (hc ▸ parentPort central)
      (childPort central) (length central) ≃g graph E V G parentPort childPort length from
    { toEquiv := Equiv.ofBijective (singleConnectorMap central V length)
        (singleConnectorMap_bijective central unique V length)
      map_rel_iff' := fun {x y} => singleConnectorMap_adj E central unique hc V G parentPort childPort length x y }).symm

@[simp] theorem singleConnectorIso_root (x : V root) :
    singleConnectorIso E central unique hc V G parentPort childPort length (.inl ⟨root,x⟩) =
      .inl (.inl x) :=
  (singleConnectorIso E central unique hc V G parentPort childPort length).toEquiv.apply_symm_apply (.inl (.inl x))

@[simp] theorem singleConnectorIso_child (x : V central.val) :
    singleConnectorIso E central unique hc V G parentPort childPort length (.inl ⟨central.val,x⟩) =
      .inl (.inr x) :=
  (singleConnectorIso E central unique hc V G parentPort childPort length).toEquiv.apply_symm_apply (.inl (.inr x))

@[simp] theorem singleConnectorIso_internal (x : Fin (length central)) :
    singleConnectorIso E central unique hc V G parentPort childPort length (.inr ⟨central,x⟩) =
      .inr x :=
  (singleConnectorIso E central unique hc V G parentPort childPort length).toEquiv.apply_symm_apply (.inr x)

include unique in
theorem singleConnector_parent_eq_root : E.parent central.val = root := by
  by_contra h
  have he := congrArg Subtype.val (unique ⟨E.parent central.val,h⟩)
  have hl := E.parent_lt central.val central.property
  dsimp at he
  rw [he] at hl
  omega

end ExactPath.DecoratedContraction
