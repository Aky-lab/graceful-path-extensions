import ExactPath.PacketContractionTopology

namespace ExactPath.PacketContraction
attribute [local instance] Classical.propDecidable

noncomputable def centralLengths (D : OrderedBranchPacketData) (c : D.E) (e : D.E) : ℕ :=
  if e = c then D.length e + 1 else D.length e

noncomputable def centralVertex (D : OrderedBranchPacketData) (c : D.E) :
    D.Vertex → Σ e, Fin (centralLengths D c e)
  | none => ⟨c, ⟨0, by simp [centralLengths]⟩⟩
  | some ⟨e, i⟩ => ⟨e, ⟨i.val + if e = c then 1 else 0, by
      classical
      have := i.isLt
      simp only [centralLengths]
      split_ifs <;> omega⟩⟩

theorem centralVertex_bijective (D : OrderedBranchPacketData) (c : D.E) :
    Function.Bijective (centralVertex D c) := by
  classical
  constructor
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        rcases y with ⟨e, i⟩
        have he := congrArg Sigma.fst h
        change c = e at he
        subst e
        have hv := congrArg (fun z => z.2.val) h
        simp [centralVertex] at hv
    | some x =>
      rcases x with ⟨e, i⟩
      cases y with
      | none =>
        have he := congrArg Sigma.fst h
        change e = c at he
        subst e
        have hv := congrArg (fun z => z.2.val) h
        simp [centralVertex] at hv
      | some y =>
        rcases y with ⟨f, j⟩
        have he := congrArg Sigma.fst h
        change e = f at he
        subst f
        have hv := congrArg (fun z => z.2.val) h
        have hij : i = j := by
          apply Fin.ext
          simpa [centralVertex] using hv
        subst j
        rfl
  · rintro ⟨e, i⟩
    by_cases he : e = c
    · subst e
      by_cases hi : i.val = 0
      · refine ⟨none, ?_⟩
        simp only [centralVertex]
        apply congrArg (Sigma.mk c)
        exact Fin.ext hi.symm
      · let j : Fin (D.length c) := ⟨i.val - 1, by
          have := i.isLt
          simp [centralLengths] at this
          omega⟩
        refine ⟨some ⟨c, j⟩, ?_⟩
        simp only [centralVertex, ↓reduceIte]
        apply congrArg (Sigma.mk c)
        apply Fin.ext
        dsimp [j]
        omega
    · let j : Fin (D.length e) := ⟨i.val, by
        have := i.isLt
        simpa [centralLengths, he] using this⟩
      refine ⟨some ⟨e, j⟩, ?_⟩
      simp [centralVertex, he, j]

noncomputable def centralVertexEquiv (D : OrderedBranchPacketData) (c : D.E) :
    D.Vertex ≃ Σ e, Fin (centralLengths D c e) :=
  Equiv.ofBijective (centralVertex D c) (centralVertex_bijective D c)

theorem centralVertex_adj (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c = none) (x y : D.Vertex) :
    ((centralSkeleton D c hc).graph (centralLengths D c)).Adj
      (centralVertex D c x) (centralVertex D c y) ↔ D.graph.Adj x y := by
  classical
  have hcpos : D.length c ≠ 0 := Nat.ne_of_gt (D.positive c)
  cases x with
  | none =>
    cases y with
    | none => simp [Skeleton.graph, centralVertex, centralSkeleton]
    | some y =>
      rcases y with ⟨e, i⟩
      by_cases he : e = c
      · subst e
        simp [Skeleton.graph, centralVertex, centralSkeleton, OrderedBranchPacketData.graph, hc]
      · cases hp : D.parent e <;>
          simp [Skeleton.graph, centralVertex, centralSkeleton, OrderedBranchPacketData.graph,
            he, Ne.symm he, hc, hp, Skeleton.atEnd, centralLengths, hcpos]
  | some x =>
    rcases x with ⟨e, i⟩
    cases y with
    | none =>
      by_cases he : e = c
      · subst e
        simp [Skeleton.graph, centralVertex, centralSkeleton, OrderedBranchPacketData.graph, hc]
      · cases hp : D.parent e <;>
          simp [Skeleton.graph, centralVertex, centralSkeleton, OrderedBranchPacketData.graph,
            he, Ne.symm he, hc, hp, Skeleton.atEnd, centralLengths, hcpos]
    | some y =>
      rcases y with ⟨f, j⟩
      by_cases he : e = c <;> by_cases hf : f = c
      all_goals try have he' := Ne.symm he
      all_goals try have hf' := Ne.symm hf
      all_goals try subst e
      all_goals try subst f
      all_goals try (cases hp : D.parent e)
      all_goals try (cases hq : D.parent f)
      all_goals simp_all [Skeleton.graph, centralVertex, centralSkeleton,
        OrderedBranchPacketData.graph, Skeleton.atEnd, centralLengths]

theorem centralLengths_positive (D : OrderedBranchPacketData) (c : D.E) :
    ∀ e, 0 < centralLengths D c e := by
  intro e
  have := D.positive e
  unfold centralLengths
  split_ifs <;> omega

/-- The independent central-group graph is exactly the original simultaneous subdivision. -/
noncomputable def centralGraphIso (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c = none) :
    (centralSkeleton D c hc).graph (centralLengths D c) ≃g D.graph :=
  (show D.graph ≃g (centralSkeleton D c hc).graph (centralLengths D c) from {
    toEquiv := centralVertexEquiv D c
    map_rel_iff' := by intro x y; exact centralVertex_adj D c hc x y }).symm

@[simp] theorem centralGraphIso_vertex (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c = none) (x : D.Vertex) :
    centralGraphIso D c hc (centralVertex D c x) = x :=
  (centralVertexEquiv D c).symm_apply_apply x

/-- Root coordinate zero and every original edge endpoint remain individually named. -/
noncomputable def centralOriginalVertex (D : OrderedBranchPacketData) (c : D.E) :
    Option D.E ↪ Σ e, Fin (centralLengths D c e) :=
  D.originalVertex.trans (centralVertexEquiv D c).toEmbedding

@[simp] theorem centralGraphIso_original (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c = none) (v : Option D.E) :
    centralGraphIso D c hc (centralOriginalVertex D c v) = D.originalVertex v :=
  centralGraphIso_vertex D c hc (D.originalVertex v)

@[simp] theorem centralGraphIso_root (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c = none) :
    centralGraphIso D c hc ⟨c, ⟨0, centralLengths_positive D c c⟩⟩ = none :=
  centralGraphIso_vertex D c hc none

@[simp] theorem centralGraphIso_central (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c = none) (i : Fin (D.length c)) :
    centralGraphIso D c hc ⟨c, ⟨i.val + 1, by
      simpa [centralLengths] using Nat.add_lt_add_right i.isLt 1⟩⟩ = some ⟨c, i⟩ := by
  simpa [centralVertex] using centralGraphIso_vertex D c hc (some ⟨c, i⟩)

@[simp] theorem centralGraphIso_other (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c = none) (e : D.E) (he : e ≠ c) (i : Fin (D.length e)) :
    centralGraphIso D c hc ⟨e, ⟨i.val, by simpa [centralLengths, he] using i.isLt⟩⟩ =
      some ⟨e, i⟩ := by
  simpa [centralVertex, he] using centralGraphIso_vertex D c hc (some ⟨e, i⟩)

end ExactPath.PacketContraction
