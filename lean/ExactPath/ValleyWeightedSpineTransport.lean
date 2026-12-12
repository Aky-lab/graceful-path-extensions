import ExactPath.ValleyWeightedSpineIso
import ExactPath.ValleyPatternSpine

namespace ExactPath.ValleyPattern.WeightedSpine

noncomputable def nonrootEquiv {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} (e : G ≃g H) : {v : V // v≠r} ≃ {w : W // w≠e r} where
  toFun v := ⟨e v.val,by intro h; exact v.property (e.injective h)⟩
  invFun w := ⟨e.symm w.val,by intro h; apply w.property; simpa using congrArg e h⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv w := Subtype.ext (e.apply_symm_apply w.val)

noncomputable def transportNaming {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} (E : RootedEdgeEncoding G r) (e : G ≃g H)
    (len : {w : W // w≠e r} → ℕ) (hlen : ∀w,0<len w) :
    OrderedBranchPacketData.Naming
      (OrderedBranchPacketData.ofRooted E (fun v=>len (nonrootEquiv e v)) (fun v=>hlen _))
      (OrderedBranchPacketData.ofRooted (E.transport e) len hlen) where
  edge := nonrootEquiv e
  length_eq _ := rfl
  parent_eq v := by
    classical
    change (if h : E.parent v.val=r then none else some ⟨E.parent v.val,h⟩).map (nonrootEquiv e) =
      (if h : e (E.parent (e.symm (e v.val)))=e r then none else
        some ⟨e (E.parent (e.symm (e v.val))),h⟩)
    rw [e.symm_apply_apply]
    by_cases h : E.parent v.val=r
    · simp [h]
    · have he : e (E.parent v.val)≠e r := fun hh=>h (e.injective hh)
      simp [h,he,nonrootEquiv]

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hG : G.IsTree)

/-- The literal canonical spine coordinate graph, transported back to the
original vertex identities. -/
noncomputable def coreIso :
    coreGraph P.walk.length P.Off (P.attachmentIndex G hG) ≃g G :=
  (show coreGraph P.walk.length P.Off (P.attachmentIndex G hG) ≃g
    P.coordinateGraph G hG from
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro x y
        cases x <;> cases y <;>
          simp [coreGraph,Spine.coordinateGraph,SimpleGraph.pathGraph_adj] }).trans
    (P.coordinateIso G hG)

@[simp] theorem coreIso_right :
    coreIso G P hG (.inl (Fin.last P.walk.length))=P.right := by
  change P.vertexEquiv G hG (.inl (Fin.last P.walk.length))=P.right
  rw [Spine.vertexEquiv_left]
  exact SimpleGraph.Walk.getVert_length _

noncomputable def actualRoot : V := coreIso G P hG (.inl (Fin.last P.walk.length))

@[simp] theorem actualRoot_eq : actualRoot G P hG=P.right := coreIso_right G P hG

noncomputable def actualEncoding : RootedEdgeEncoding G (actualRoot G P hG) := by
  classical
  exact (encoding P.walk.length P.Off (P.attachmentIndex G hG)).transport (coreIso G P hG)

noncomputable def actualEdges : EdgeNames P.walk.length P.Off ≃
    {v : V // v≠actualRoot G P hG} :=
  (edgeNames P.walk.length P.Off).trans (nonrootEquiv (coreIso G P hG))

noncomputable def spineLength (len : {v : V // v≠actualRoot G P hG} → ℕ)
    (i : Fin P.walk.length) := len (actualEdges G P hG (.inl i))

noncomputable def armLength (len : {v : V // v≠actualRoot G P hG} → ℕ)
    (a : P.Off) := len (actualEdges G P hG (.inr a))

/-- Actual incoming-edge subdivision lengths are carried, unchanged, into
the flat weighted spine. No representation or graph-isomorphism premise. -/
noncomputable def actualFlatIso
    (len : {v : V // v≠actualRoot G P hG} → ℕ) (hlen : ∀v,0<len v) :
    (OrderedBranchPacketData.ofRooted (actualEncoding G P hG) len hlen).graph ≃g
      flatSpineGraph (∑i,spineLength G P hG len i) P.Off
        (fun a=>prefixAt (spineLength G P hG len) (P.attachmentIndex G hG a))
        (armLength G P hG len) := by
  classical
  let L := spineLength G P hG len
  let S := armLength G P hG len
  let hL : ∀i,0<L i := fun i=>hlen _
  let hS : ∀a,0<S a := fun a=>hlen _
  let T := transportNaming (encoding P.walk.length P.Off (P.attachmentIndex G hG))
    (coreIso G P hG) len hlen
  let N : OrderedBranchPacketData.Naming
      (packets P.walk.length P.Off (P.attachmentIndex G hG) L S hL hS)
      (OrderedBranchPacketData.ofRooted (actualEncoding G P hG) len hlen) :=
    { edge := actualEdges G P hG
      length_eq := by intro e; cases e <;> rfl
      parent_eq := by
        intro e
        calc
          _ = ((edgeParent P.walk.length P.Off (P.attachmentIndex G hG) e).map
              (edgeNames P.walk.length P.Off)).map (nonrootEquiv (coreIso G P hG)) := by
            simp only [actualEdges,Equiv.coe_trans,Option.map_map]
            rfl
          _ = _ := by
            rw [edgeNames_parent]
            exact T.parent_eq (edgeNames P.walk.length P.Off e) }
  exact N.graphIso.symm.trans (flatIso (P.attachmentIndex G hG) L S hL hS)

end ExactPath.ValleyPattern.WeightedSpine
