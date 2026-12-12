import ExactPath.OrderedBranchOriginalVertices

namespace ExactPath

/-- Canonical names for original vertices: root, or the child naming its
unique incoming edge. -/
noncomputable def orderedBranchRootedNames {V : Type} (r : V) :
    V ≃ Option {v : V // v≠r} := by
  classical
  exact
    { toFun := fun v => if h : v=r then none else some ⟨v,h⟩
      invFun := fun x => match x with | none => r | some e => e.val
      left_inv := by intro v; by_cases h : v=r <;> simp [h]
      right_inv := by intro x; cases x with
        | none => simp
        | some e => simp [e.property] }

/-- Embed every original vertex in an arbitrary positive-length simultaneous
subdivision. Nonselected edges may have length one. -/
noncomputable def orderedBranchOriginalEmbedding {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e, 0<length e) :
    V ↪ (OrderedBranchPacketData.ofRooted R length positive).Vertex :=
  (orderedBranchRootedNames r).toEmbedding.trans
    (OrderedBranchPacketData.ofRooted R length positive).originalVertex

@[simp] theorem orderedBranchOriginalEmbedding_root {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e, 0<length e) :
    orderedBranchOriginalEmbedding R length positive r = none := by
  simp [orderedBranchOriginalEmbedding, orderedBranchRootedNames,
    OrderedBranchPacketData.originalVertex]
  rfl

@[simp] theorem orderedBranchOriginalEmbedding_child {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e, 0<length e) (e : {v : V // v≠r}) :
    orderedBranchOriginalEmbedding R length positive e.val = some ⟨e,pathLast (positive e)⟩ := by
  simp [orderedBranchOriginalEmbedding, orderedBranchRootedNames,
    OrderedBranchPacketData.originalVertex, e.property]
  rfl

namespace OrderedBranchPacketData

/-- All vertices on one actual source edge, including its original parent. -/
def edgePath (D : OrderedBranchPacketData) (e : D.E) :
    Fin (D.length e+1) → D.Vertex :=
  Fin.cases (D.tip (D.parent e)) (fun i => some ⟨e,i⟩)

@[simp] theorem edgePath_first (D : OrderedBranchPacketData) (e : D.E) :
    D.edgePath e 0 = D.tip (D.parent e) := rfl

@[simp] theorem edgePath_succ (D : OrderedBranchPacketData) (e : D.E) (i : Fin (D.length e)) :
    D.edgePath e i.succ = some ⟨e,i⟩ := rfl

/-- Distinct source positions remain distinct, including both endpoints. -/
theorem edgePath_injective (D : OrderedBranchPacketData) (e : D.E) :
    Function.Injective (D.edgePath e) := by
  intro x y h
  induction x using Fin.cases with
  | zero =>
    induction y using Fin.cases with
    | zero => rfl
    | succ y =>
      change D.tip (D.parent e) = some ⟨e,y⟩ at h
      cases hp : D.parent e with
      | none => simp [hp, tip] at h
      | some f =>
        have hf : f=e := by simpa [hp, tip] using congrArg (Option.map Sigma.fst) h
        subst f
        exact False.elim (D.parent_ne e hp)
  | succ x =>
    induction y using Fin.cases with
    | zero =>
      change some ⟨e,x⟩ = D.tip (D.parent e) at h
      cases hp : D.parent e with
      | none => simp [hp, tip] at h
      | some f =>
        have hf : e=f := by simpa [hp, tip] using congrArg (Option.map Sigma.fst) h
        subst f
        exact False.elim (D.parent_ne e hp)
    | succ y =>
      have hh : x=y := by simpa only [edgePath_succ, Option.some.injEq, Sigma.mk.inj_iff,
        heq_eq_eq, true_and] using h
      exact congrArg Fin.succ hh

/-- Each source edge is a literal simple path of its prescribed length.
The statement holds for arbitrary positive lengths, independently of alpha
labels or ordering hypotheses. -/
def edgePathHom (D : OrderedBranchPacketData) (e : D.E) :
    SimpleGraph.pathGraph (D.length e+1) →g D.graph where
  toFun := D.edgePath e
  map_rel' := by
    intro x y h
    change D.graph.Adj (D.edgePath e x) (D.edgePath e y)
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => exact False.elim (by simpa using h)
      | succ y =>
        have hy : y.val=0 := by simpa [SimpleGraph.pathGraph_adj] using h
        cases hp : D.parent e with
        | none => simp [edgePath, hp, tip, graph, hy]
        | some f =>
          simp only [edgePath_first, edgePath_succ, hp, tip]
          apply Or.inr (Or.inl ?_)
          exact ⟨hp, by have := D.positive f; simp [pathLast]; omega, hy⟩
    | succ x =>
      induction y using Fin.cases with
      | zero =>
        have hx : x.val=0 := by simpa [SimpleGraph.pathGraph_adj] using h
        cases hp : D.parent e with
        | none => simp [edgePath, hp, tip, graph, hx]
        | some f =>
          simp only [edgePath_first, edgePath_succ, hp, tip]
          apply Or.inr (Or.inr ?_)
          exact ⟨hp, by have := D.positive f; simp [pathLast]; omega, hx⟩
      | succ y =>
        apply Or.inl
        exact ⟨rfl, by simpa [SimpleGraph.pathGraph_adj] using h⟩

end OrderedBranchPacketData
end ExactPath
