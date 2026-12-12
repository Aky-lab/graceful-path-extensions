import ExactPath.StarConnectorTransport

namespace ExactPath
universe u

/-- Endpoint of a pendant path, including the zero-vertex path. -/
def pendantEnd {V : Type u} (r : V) : (k : ℕ) → V ⊕ Fin k
  | 0 => .inl r
  | k+1 => pendantTip (k+1) (by omega)

def connectorPendantEquiv (V W : Type u) (k : ℕ) :
    V ⊕ (W ⊕ Fin k) ≃ (V ⊕ W) ⊕ Fin k :=
  (Equiv.sumAssoc V W (Fin k)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm)

/-- An exact connector is a peripheral pendant path plus its final bridge. -/
def connectorPendantBridgeIso {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) (k : ℕ) :
    bridgeGraph G (pendantGraph H s k) r (pendantEnd s k) ≃g
      connectorGraph G H r s k where
  toEquiv := connectorPendantEquiv V W k
  map_rel_iff' := by
    intro a b
    rcases a with a | (a|a) <;> rcases b with b | (b|b) <;>
      cases k <;>
      dsimp [connectorPendantEquiv, connectorGraph, pendantGraph, pendantEnd, pendantTip, pathLast] <;>
      simp [SimpleGraph.pathGraph_adj, Fin.ext_iff, -Fin.val_eq_zero_iff]
    all_goals
      try have ha := a.isLt
      try have hb := b.isLt
      omega

/-- Arbitrary core trees connected by the literal exact-length path remain a tree. -/
theorem connectorGraph_isTree {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) (k : ℕ) (hG : G.IsTree) (hH : H.IsTree) :
    (connectorGraph G H r s k).IsTree :=
  (connectorPendantBridgeIso G H r s k).isTree_iff.mp
    (bridgeGraph_isTree G (pendantGraph H s k) r (pendantEnd s k) hG
      (pendantGraph_isTree H s k hH))

/-- Literal vertex set for a star with a distinguished connector. Component zero
contains the original center, the distinguished peripheral core and exactly `k₀`
indexed internal vertices. Every other component retains its peripheral core and
exactly `k i` indexed internal vertices. No extra vertices or quotients occur. -/
def StarConnectorVertex {h : ℕ} (C D : Type u) (P : Fin h → Type u)
    (k₀ : ℕ) (k : Fin h → ℕ) : Fin (h+1) → Type u :=
  Fin.cases ((C ⊕ D) ⊕ Fin k₀) (fun i => P i ⊕ Fin (k i))

instance starConnectorVertexFintype {h : ℕ} (C D : Type u) (P : Fin h → Type u)
    [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
    (k₀ : ℕ) (k : Fin h → ℕ) (i : Fin (h+1)) :
    Fintype (StarConnectorVertex C D P k₀ k i) :=
  by induction i using Fin.cases <;> dsimp [StarConnectorVertex] <;> infer_instance

/-- Exact vertex accounting: no padding vertices are present. -/
theorem starConnectorVertex_card {h : ℕ} (C D : Type u) (P : Fin h → Type u)
    [Fintype C] [Fintype D] [∀ i, Fintype (P i)] (k₀ : ℕ) (k : Fin h → ℕ) :
    Fintype.card (Σ i, StarConnectorVertex C D P k₀ k i) =
      Fintype.card C+Fintype.card D+k₀+∑ i, (Fintype.card (P i)+k i) := by
  rw [Fintype.card_sigma, Fin.sum_univ_succ]
  simp only [← Nat.card_eq_fintype_card]
  simp [StarConnectorVertex]

/-- The distinguished piece contains its whole connector. Every other piece is
its peripheral tree with the final bridge toward the center removed. -/
def starConnectorPieces {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (s : ∀ i, P i) (k₀ : ℕ) (k : Fin h → ℕ) :
    ∀ i, SimpleGraph (StarConnectorVertex C D P k₀ k i) :=
  Fin.cases (connectorGraph G H r₀ s₀ k₀) (fun i => pendantGraph (Q i) (s i) (k i))

/-- Actual star target, preserving all original vertices and prescribed ports.
The `i`th path has precisely `k i + 1` edges; the distinguished path has `k₀+1`.
Central attachment vertices may repeat without any restriction. -/
def starConnectorGraph {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (r : Fin h → C) (s : ∀ i, P i)
    (k₀ : ℕ) (k : Fin h → ℕ) : SimpleGraph (Σ i, StarConnectorVertex C D P k₀ k i) :=
  packetGraph _ (starConnectorPieces G H Q r₀ s₀ s k₀ k)
    (fun i => .inl (.inl (r i))) (fun i => pendantEnd (s i) (k i))

theorem starConnectorGraph_isTree {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    [Finite C] [Finite D] [∀ i, Finite (P i)]
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (r : Fin h → C) (s : ∀ i, P i)
    (k₀ : ℕ) (k : Fin h → ℕ) (hG : G.IsTree) (hH : H.IsTree)
    (hQ : ∀ i, (Q i).IsTree) :
    (starConnectorGraph G H Q r₀ s₀ r s k₀ k).IsTree := by
  haveI : ∀ i, Finite (StarConnectorVertex C D P k₀ k i) := by
    intro i
    induction i using Fin.cases <;> dsimp [StarConnectorVertex] <;> infer_instance
  apply packetGraph_isTree
  intro i
  induction i using Fin.cases with
  | zero => exact connectorGraph_isTree G H r₀ s₀ k₀ hG hH
  | succ i => exact pendantGraph_isTree (Q i) (s i) (k i) (hQ i)

end ExactPath
