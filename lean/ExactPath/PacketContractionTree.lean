import ExactPath.PacketContractionCentral

namespace ExactPath.PacketContraction
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite rooted parent encoding already certifies the underlying graph is a tree. -/
theorem rootedEncoding_isTree {V : Type} [Fintype V] {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) : G.IsTree := by
  classical
  letI : Nonempty V := ⟨r⟩
  have hr (v : V) : G.Reachable r v := by
    have h := R.root_ancestor v
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b d h hs ih =>
      exact ih.trans ((R.adj_iff b d).mpr (Or.inr ⟨hs.1, hs.2⟩)).reachable
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun v w => (hr v).symm.trans (hr w)⟩, ?_⟩
  rw [← Nat.card_congr R.edgeEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype_compl, Fintype.card_unique]
  have := Fintype.card_pos (α := V)
  omega

/-- A strictly decreasing parent map, with exactly the parent edges, certifies a finite tree. -/
theorem parentGraph_isTree {V : Type} [Fintype V] (G : SimpleGraph V) (r : V)
    (p : V → V) (rank : V → ℕ)
    (hlt : ∀ v, v ≠ r → rank (p v) < rank v)
    (hadj : ∀ v w, G.Adj v w ↔ (v ≠ r ∧ p v = w) ∨ (w ≠ r ∧ p w = v)) :
    G.IsTree := by
  classical
  letI : Nonempty V := ⟨r⟩
  have hr (v : V) : G.Reachable r v := by
    induction hn : rank v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = r
      · subst v; exact SimpleGraph.Reachable.refl _
      · exact (ih (rank (p v)) (hn ▸ hlt v hv) (p v) rfl).trans
          ((hadj (p v) v).mpr (Or.inr ⟨hv, rfl⟩)).reachable
  let edge : {v : V // v ≠ r} → G.edgeSet := fun v =>
    ⟨s(p v.val, v.val), (hadj _ _).mpr (Or.inr ⟨v.property, rfl⟩)⟩
  have he : Function.Surjective edge := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ v w =>
      rcases (hadj v w).mp he with ⟨hv, hp⟩ | ⟨hw, hp⟩
      · refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
        change s(p v, v) = s(v, w)
        rw [hp]
        exact Sym2.eq_swap
      · refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
        change s(p w, w) = s(v, w)
        rw [hp]
  have hconn : G.Connected := ⟨fun v w => (hr v).symm.trans (hr w)⟩
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  have hcard := Nat.card_le_card_of_surjective edge he
  have hlo := hconn.card_vert_le_card_edgeSet_add_one
  have hv : Nat.card {v : V // v ≠ r} + 1 = Nat.card V := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_unique]
    have := Fintype.card_pos (α := V)
    omega
  omega

namespace Skeleton

noncomputable def endpoint (S : Skeleton) (n : S.Group → ℕ) (hn : ∀ e, 0 < n e)
    (e : S.Group) (b : Bool) : Σ e, Fin (n e) :=
  ⟨e, if b then ⟨n e - 1, by have := hn e; omega⟩ else ⟨0, hn e⟩⟩

noncomputable def vertexParent (S : Skeleton) (n : S.Group → ℕ) (hn : ∀ e, 0 < n e)
    (x : Σ e, Fin (n e)) : Σ e, Fin (n e) := by
  classical
  exact if h : x.2.val = 0 then
    match S.parent x.1 with
    | none => x
    | some (e, b) => S.endpoint n hn e b
    else ⟨x.1, ⟨x.2.val - 1, by have := x.2.isLt; omega⟩⟩

theorem sigmaFin_eq_iff {A : Type} {n : A → ℕ} (x y : Σ e, Fin (n e)) :
    x = y ↔ x.1 = y.1 ∧ x.2.val = y.2.val := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rcases x with ⟨e, i⟩
    rcases y with ⟨f, j⟩
    rintro ⟨h, hv⟩
    dsimp only at h hv
    subst f
    have := Fin.ext hv
    subst j
    rfl

theorem endpoint_eq_iff (S : Skeleton) (n : S.Group → ℕ) (hn : ∀ e, 0 < n e)
    (e : S.Group) (b : Bool) (y : Σ e, Fin (n e)) :
    S.endpoint n hn e b = y ↔ e = y.1 ∧ atEnd y.2 b := by
  rcases y with ⟨f, j⟩
  rw [sigmaFin_eq_iff]
  cases b <;> simp only [endpoint, atEnd, Bool.false_eq_true, ↓reduceIte]
  · exact and_congr_right (fun h => eq_comm)
  · constructor
    · rintro ⟨rfl, h⟩
      have := hn e
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by omega⟩

theorem vertexParent_eq_iff (S : Skeleton) (n : S.Group → ℕ) (hn : ∀ e, 0 < n e)
    (c : S.Group) (hc : ∀ e, S.parent e = none ↔ e = c)
    (x y : Σ e, Fin (n e)) :
    (x ≠ ⟨c, ⟨0, hn c⟩⟩ ∧ S.vertexParent n hn x = y) ↔
      (x.1 = y.1 ∧ y.2.val + 1 = x.2.val) ∨
      (∃ b, S.parent x.1 = some (y.1,b) ∧ atEnd y.2 b ∧ x.2.val = 0) := by
  classical
  by_cases hi : x.2.val = 0
  · cases hp : S.parent x.1 with
    | none =>
      have hx : x = ⟨c, ⟨0, hn c⟩⟩ := (sigmaFin_eq_iff _ _).mpr ⟨(hc x.1).mp hp, hi⟩
      simp [hx, ← (hc c), hi, hp]
    | some p =>
      rcases p with ⟨e, b⟩
      have hx : x ≠ ⟨c, ⟨0, hn c⟩⟩ := by
        intro h
        have he := (sigmaFin_eq_iff _ _).mp h
        have hh := (hc x.1).mpr he.1
        rw [hp] at hh
        contradiction
      rw [and_iff_right hx]
      simp only [vertexParent, hi, ↓reduceDIte, hp,
        endpoint_eq_iff, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_or,
        Option.some.injEq, Prod.mk.injEq, and_true]
      cases b <;> simp [atEnd, eq_comm]
  · have hx : x ≠ ⟨c, ⟨0, hn c⟩⟩ := by
      intro h
      exact hi ((sigmaFin_eq_iff _ _).mp h).2
    rw [and_iff_right hx]
    simp only [vertexParent, hi, ↓reduceDIte,
      sigmaFin_eq_iff, and_false, exists_false, or_false]
    exact and_congr_right (fun _ => by omega)

theorem vertexParent_adj (S : Skeleton) (n : S.Group → ℕ) (hn : ∀ e, 0 < n e)
    (c : S.Group) (hc : ∀ e, S.parent e = none ↔ e = c)
    (x y : Σ e, Fin (n e)) :
    (S.graph n).Adj x y ↔
      (x ≠ ⟨c, ⟨0, hn c⟩⟩ ∧ S.vertexParent n hn x = y) ∨
      (y ≠ ⟨c, ⟨0, hn c⟩⟩ ∧ S.vertexParent n hn y = x) := by
  rw [S.vertexParent_eq_iff n hn c hc, S.vertexParent_eq_iff n hn c hc]
  simp only [graph]
  constructor
  · rintro (⟨he, h | h⟩ | h | h)
    · exact Or.inr (Or.inl ⟨he.symm, h⟩)
    · exact Or.inl (Or.inl ⟨he, h⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  · rintro ((⟨he,h⟩ | h) | (⟨he,h⟩ | h))
    · exact Or.inl ⟨he, Or.inr h⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨he.symm, Or.inl h⟩
    · exact Or.inr (Or.inl h)

/-- Positive path groups attached along a rooted, decreasing parent relation form a tree. -/
theorem graph_isTree (S : Skeleton) [Fintype S.Group]
    (n : S.Group → ℕ) (hn : ∀ e, 0 < n e) (c : S.Group)
    (hc : ∀ e, S.parent e = none ↔ e = c)
    (rank : S.Group → ℕ)
    (hrank : ∀ e f b, S.parent e = some (f,b) → rank f < rank e) :
    (S.graph n).IsTree := by
  classical
  let M := Finset.univ.sup n + 1
  have hM (e : S.Group) : n e < M :=
    Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ e))
  apply parentGraph_isTree (S.graph n) ⟨c, ⟨0, hn c⟩⟩ (S.vertexParent n hn)
    (fun x => rank x.1 * M + x.2.val)
  · rintro ⟨e, i⟩ hx
    by_cases hi : i.val = 0
    · cases hp : S.parent e with
      | none =>
        have he := (hc e).mp hp
        apply False.elim
        apply hx
        exact (sigmaFin_eq_iff _ _).mpr ⟨he, hi⟩
      | some p =>
        rcases p with ⟨f, b⟩
        have hr := hrank e f b hp
        have hmul := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hr)
        have hf := hM f
        have hv : S.vertexParent n hn ⟨e, i⟩ = S.endpoint n hn f b := by
          simp [vertexParent, hi, hp]
        change rank (S.vertexParent n hn ⟨e, i⟩).1 * M +
          (S.vertexParent n hn ⟨e, i⟩).2.val < rank e * M + i.val
        rw [hv]
        cases b <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte]
        all_goals simp only [Nat.succ_mul] at hmul
        all_goals omega
    · have hv : S.vertexParent n hn ⟨e, i⟩ =
          ⟨e, ⟨i.val - 1, by have := i.isLt; omega⟩⟩ := by
        simp [vertexParent, hi]
      change rank (S.vertexParent n hn ⟨e, i⟩).1 * M +
        (S.vertexParent n hn ⟨e, i⟩).2.val < rank e * M + i.val
      rw [hv]
      simp only
      omega
  · exact S.vertexParent_adj n hn c hc

end Skeleton

/-- Absorbing the central root preserves a strictly decreasing parent rank. -/
theorem centralSkeleton_parent_rank (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c = none) (rank : D.E → ℕ) (hpos : ∀ e, 0 < rank e)
    (hrank : ∀ e f, D.parent e = some f → rank f < rank e) :
    ∀ e f b, (centralSkeleton D c hc).parent e = some (f,b) →
      (if f = c then 0 else rank f) < (if e = c then 0 else rank e) := by
  classical
  intro e f b h
  change (if f = c then 0 else rank f) < (if e = c then 0 else rank e)
  by_cases he : e = c
  · simp [centralSkeleton, he] at h
  · change (if e = c then none else some (match D.parent e with
        | none => (c,false) | some f => (f,true))) = some (f,b) at h
    rw [if_neg he, Option.some.injEq] at h
    cases hp : D.parent e with
    | none =>
      simp only [hp, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [he] using hpos e
    | some p =>
      simp only [hp, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      change (if (p : D.E) = c then 0 else rank p) <
        (if (e : D.E) = c then 0 else rank e)
      by_cases hp' : p = c
      · simpa [he, hp'] using hpos e
      · rw [if_neg hp', if_neg he]
        exact hrank e p hp

/-- Central absorption preserves the tree structure of any ranked parent forest. -/
theorem centralSkeleton_isTree (D : OrderedBranchPacketData) [Fintype D.E]
    (c : D.E) (hc : D.parent c = none) (n : D.E → ℕ) (hn : ∀ e, 0 < n e)
    (rank : D.E → ℕ) (hpos : ∀ e, 0 < rank e)
    (hrank : ∀ e f, D.parent e = some f → rank f < rank e) :
    ((centralSkeleton D c hc).graph n).IsTree := by
  classical
  letI : Fintype (centralSkeleton D c hc).Group := ‹Fintype D.E›
  apply Skeleton.graph_isTree (centralSkeleton D c hc) n hn c
    (rank := fun e => if e = c then 0 else rank e)
  · intro e
    by_cases he : e = c
    · simp [centralSkeleton, he]
    · cases hp : D.parent e <;> simp [centralSkeleton, he, hp]
  · exact centralSkeleton_parent_rank D c hc rank hpos hrank

/-- For an actual rooted tree encoding, arbitrary positive packet counts give an actual tree.
No target-tree or target-isomorphism provider is required. -/
theorem centralSkeleton_ofRooted_isTree {V : Type} [Fintype V]
    {G : SimpleGraph V} {r : V} (R : RootedEdgeEncoding G r)
    (lengths : {v : V // v ≠ r} → ℕ) (positive : ∀ e, 0 < lengths e)
    (c : {v : V // v ≠ r})
    (hc : (OrderedBranchPacketData.ofRooted R lengths positive).parent c = none)
    (n : {v : V // v ≠ r} → ℕ) (hn : ∀ e, 0 < n e) :
    ((centralSkeleton (OrderedBranchPacketData.ofRooted R lengths positive) c hc).graph n).IsTree := by
  classical
  letI : Fintype (OrderedBranchPacketData.ofRooted R lengths positive).E :=
    inferInstanceAs (Fintype {v : V // v ≠ r})
  apply centralSkeleton_isTree (OrderedBranchPacketData.ofRooted R lengths positive) c hc n hn
    (fun e => R.rank e.val)
  · intro e
    have h := R.parent_lt e.val e.property
    omega
  · intro e f hp
    have h := R.parent_lt e.val e.property
    simp only [OrderedBranchPacketData.ofRooted] at hp
    split_ifs at hp with he
    have hv := congrArg (fun z : Option {v : V // v ≠ r} => z.map Subtype.val) hp
    simp only [Option.map_some, Option.some.injEq] at hv
    simpa only [hv] using h

end
end ExactPath.PacketContraction
