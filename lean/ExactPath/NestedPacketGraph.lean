import ExactPath.BlockJoinGraph

namespace ExactPath

universe u
variable {h : ℕ} (V : Fin (h + 1) → Type u)
  (G : ∀ i, SimpleGraph (V i)) (r : Fin h → V 0) (w : ∀ i : Fin h, V i.succ)

/-- Actual edge identifiers for the packet star: internal edges and bridges. -/
abbrev PacketEdge := (Σ i, (G i).edgeSet) ⊕ Fin h

/-- Literal unordered endpoints, preserving the full constituent graphs. -/
def packetEndpoints : PacketEdge V G → Sym2 (Σ i, V i)
  | .inl ⟨i, e⟩ => e.val.map (Sigma.mk i)
  | .inr i => s(⟨0, r i⟩, ⟨i.succ, w i⟩)

/-- A star of graphs, with independently chosen ports in the central graph. -/
def packetGraph : SimpleGraph (Σ i, V i) :=
  SimpleGraph.fromEdgeSet (Set.range (packetEndpoints V G r w))

 theorem packetEndpoints_injective : Function.Injective (packetEndpoints V G r w) := by
  intro a b hab
  cases a with
  | inl a =>
    rcases a with ⟨i, e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      cases b with
      | inl b =>
        rcases b with ⟨j, e, he⟩
        induction e using Sym2.inductionOn with
        | _ z t =>
          have hi : i = j := by
            have hh := congrArg (Sym2.map Sigma.fst) hab
            simpa [packetEndpoints] using hh
          subst j
          have hh : s(x,y) = s(z,t) :=
            Sym2.map.injective (show Function.Injective (Sigma.mk i : V i → Σ j, V j) from fun _ _ hh => eq_of_heq (Sigma.mk.inj hh).2) hab
          simp only [Sym2.eq_iff] at hh
          rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · simp [Sym2.eq_swap]
      | inr j =>
        have hh := congrArg (Sym2.map Sigma.fst) hab
        simp [packetEndpoints] at hh
        rcases hh with ⟨hh1, hh2⟩ | ⟨hh1, hh2⟩
        · exact False.elim (Fin.succ_ne_zero _ (hh2.symm.trans hh1))
        · exact False.elim (Fin.succ_ne_zero _ (hh1.symm.trans hh2))
  | inr i =>
    cases b with
    | inl b =>
      rcases b with ⟨j, e, he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hh := congrArg (Sym2.map Sigma.fst) hab
        simp [packetEndpoints] at hh
        rcases hh with ⟨hh1, hh2⟩
        exact False.elim (Fin.succ_ne_zero _ (hh2.trans hh1.symm))
    | inr j =>
      have hh := congrArg (Sym2.map Sigma.fst) hab
      simp [packetEndpoints] at hh
      exact congrArg Sum.inr hh

 theorem packetEndpoints_not_isDiag (e : PacketEdge V G) :
    ¬ (packetEndpoints V G r w e).IsDiag := by
  cases e with
  | inl e =>
    rcases e with ⟨i, e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      simpa [packetEndpoints] using (G i).ne_of_adj he
  | inr i =>
    simp only [packetEndpoints, Sym2.mk_isDiag_iff]
    intro hh
    exact Fin.succ_ne_zero i (congrArg Sigma.fst hh).symm

 theorem packetGraph_edgeSet :
    (packetGraph V G r w).edgeSet = Set.range (packetEndpoints V G r w) := by
  rw [packetGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · intro he
    refine ⟨he, ?_⟩
    obtain ⟨a, rfl⟩ := he
    exact packetEndpoints_not_isDiag V G r w a

/-- Every token is an actual edge, with its specified endpoints. -/
def packetEdge (a : PacketEdge V G) : (packetGraph V G r w).edgeSet :=
  ⟨packetEndpoints V G r w a, by rw [packetGraph_edgeSet]; exact ⟨a, rfl⟩⟩

noncomputable def packetEdgeEquiv : PacketEdge V G ≃ (packetGraph V G r w).edgeSet :=
  Equiv.ofBijective (packetEdge V G r w) ⟨
    fun _ _ hh => packetEndpoints_injective V G r w (congrArg Subtype.val hh), by
    rintro ⟨e, he⟩
    rw [packetGraph_edgeSet] at he
    obtain ⟨a, rfl⟩ := he
    exact ⟨a, rfl⟩⟩

@[simp] theorem packetEdgeEquiv_apply (a : PacketEdge V G) :
    (packetEdgeEquiv V G r w a).val = packetEndpoints V G r w a := rfl

/-- Inclusion of an entire constituent graph. -/
def packetInclusion (i : Fin (h + 1)) : G i →g packetGraph V G r w where
  toFun := Sigma.mk i
  map_rel' := by
    intro x y hxy
    change s(⟨i,x⟩, ⟨i,y⟩) ∈ (packetGraph V G r w).edgeSet
    exact (packetEdge V G r w (.inl ⟨i, ⟨s(x,y), hxy⟩⟩)).property

/-- Each constituent is exactly the induced graph on its own vertices. -/
@[simp] theorem packetGraph_adj_same (i : Fin (h + 1)) (x y : V i) :
    (packetGraph V G r w).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ (G i).Adj x y := by
  constructor
  · intro hadj
    change s(⟨i,x⟩,⟨i,y⟩) ∈ (packetGraph V G r w).edgeSet at hadj
    rw [packetGraph_edgeSet] at hadj
    obtain ⟨a, ha⟩ := hadj
    cases a with
    | inl a =>
      rcases a with ⟨j,e,he⟩
      induction e using Sym2.inductionOn with
      | _ z t =>
        have hij : j = i := by
          have hh := congrArg (Sym2.map Sigma.fst) ha
          simpa [packetEndpoints] using hh
        subst j
        have hh : s(z,t) = s(x,y) :=
          Sym2.map.injective
            (show Function.Injective (Sigma.mk i : V i → Σ j, V j) from
              fun _ _ hh => eq_of_heq (Sigma.mk.inj hh).2) ha
        change s(x,y) ∈ (G i).edgeSet
        exact hh ▸ he
    | inr j =>
      have hh := congrArg (Sym2.map Sigma.fst) ha
      simp [packetEndpoints] at hh
      rcases hh with ⟨hh1,hh2⟩
      exact False.elim (Fin.succ_ne_zero _ (hh2.trans hh1.symm))
  · exact (packetInclusion V G r w i).map_rel

 theorem packetGraph_bridge (i : Fin h) :
    (packetGraph V G r w).Adj ⟨0, r i⟩ ⟨i.succ, w i⟩ :=
  (packetEdge V G r w (.inr i)).property

/-- The only edge from the center to a peripheral graph is its chosen bridge. -/
@[simp] theorem packetGraph_adj_center (i : Fin h) (x : V 0) (y : V i.succ) :
    (packetGraph V G r w).Adj ⟨0,x⟩ ⟨i.succ,y⟩ ↔ x = r i ∧ y = w i := by
  constructor
  · intro hadj
    change s(⟨0,x⟩,⟨i.succ,y⟩) ∈ (packetGraph V G r w).edgeSet at hadj
    rw [packetGraph_edgeSet] at hadj
    obtain ⟨a, ha⟩ := hadj
    cases a with
    | inl a =>
      rcases a with ⟨j,e,he⟩
      induction e using Sym2.inductionOn with
      | _ z t =>
        have hh := congrArg (Sym2.map Sigma.fst) ha
        simp [packetEndpoints] at hh
        rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact False.elim (Fin.succ_ne_zero _ (h2.symm.trans h1))
        · exact False.elim (Fin.succ_ne_zero _ (h1.symm.trans h2))
    | inr j =>
      have hij : j = i := by
        have hh := congrArg (Sym2.map Sigma.fst) ha
        simpa [packetEndpoints] using hh
      subst j
      simp only [packetEndpoints, Sym2.eq_iff] at ha
      rcases ha with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact ⟨(eq_of_heq (Sigma.mk.inj h1).2).symm,
          (eq_of_heq (Sigma.mk.inj h2).2).symm⟩
      · exact False.elim (Fin.succ_ne_zero _ (congrArg Sigma.fst h1).symm)
  · rintro ⟨rfl,rfl⟩
    exact packetGraph_bridge V G r w i

 theorem packetGraph_connected (hc : ∀ i, (G i).Connected) :
    (packetGraph V G r w).Connected := by
  obtain ⟨a⟩ := (hc 0).nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨0,a⟩, ?_⟩
  rintro ⟨i,x⟩
  induction i using Fin.cases with
  | zero => exact (hc 0 a x).map (packetInclusion V G r w 0)
  | succ i =>
    exact ((hc 0 a (r i)).map (packetInclusion V G r w 0)).trans
      ((packetGraph_bridge V G r w i).reachable.trans
        ((hc i.succ (w i) x).map (packetInclusion V G r w i.succ)))

 theorem packetGraph_isTree [∀ i, Finite (V i)] (ht : ∀ i, (G i).IsTree) :
    (packetGraph V G r w).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨packetGraph_connected V G r w (fun i => (ht i).connected), ?_⟩
  have he := Nat.card_congr (packetEdgeEquiv V G r w)
  have hc : ∀ i, Nat.card (V i) = Nat.card (G i).edgeSet + 1 := fun i =>
    (SimpleGraph.isTree_iff_connected_and_card.mp (ht i)).2.symm
  rw [Nat.card_sum, Nat.card_sigma, Nat.card_fin] at he
  rw [Nat.card_sigma]
  simp_rw [hc]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Assemble a graceful labeling from ranks and a token palette. Neither a
whole-graph edge bijection nor a whole-graph labeling is assumed. -/
noncomputable def packetGracefulLabeling {n : ℕ}
    (rank : (Σ i, V i) ≃ Fin (n + 1))
    (palette : PacketEdge V G ≃ Fin n)
    (internalLength : ∀ i (e : (G i).edgeSet),
      edgeLength (fun x : V i => (rank ⟨i,x⟩).val) e.val =
        (palette (.inl ⟨i,e⟩)).val + 1)
    (bridgeLength : ∀ i : Fin h,
      Nat.dist (rank ⟨0,r i⟩).val (rank ⟨i.succ,w i⟩).val =
        (palette (.inr i)).val + 1) :
    GracefulLabeling (packetGraph V G r w) n where
  label := rank
  colors := (packetEdgeEquiv V G r w).symm.trans palette
  edge_length := by
    intro e
    obtain ⟨a, rfl⟩ := (packetEdgeEquiv V G r w).surjective e
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, packetEdgeEquiv_apply]
    cases a with
    | inl a =>
      rcases a with ⟨i,e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y => exact internalLength i ⟨s(x,y), he⟩
    | inr i => exact bridgeLength i

end ExactPath
