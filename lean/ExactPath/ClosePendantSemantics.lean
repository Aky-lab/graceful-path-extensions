import ExactPath.ClosePendantTheorems

/-! Exact graph semantics for the close-pendant endpoints. -/
namespace ExactPath.ClosePendant
open NestedPacket
open scoped BigOperators

 theorem vertex_card {h : ℕ} (R : Type) [Finite R] (k : Fin h → ℕ) :
    Nat.card (Σ i,Vertex R k i)=Nat.card R+∑ i,k i := by
  rw [Nat.card_sigma,Fin.sum_univ_succ]
  simp [Vertex]

 theorem old_adj {h : ℕ} {R : Type} (H : SimpleGraph R) (parent : Fin h → R)
    (k : Fin h → ℕ) (hk : ∀ i,0<k i) (v w : R) :
    (graph H parent k hk).Adj ⟨0,v⟩ ⟨0,w⟩ ↔ H.Adj v w :=
  packetGraph_adj_same (Vertex R k) (pieces H k) parent (fun i => pathFirst (hk i)) 0 v w

 theorem path_adj {h : ℕ} {R : Type} (H : SimpleGraph R) (parent : Fin h → R)
    (k : Fin h → ℕ) (hk : ∀ i,0<k i) (i : Fin h) (v w : Fin (k i)) :
    (graph H parent k hk).Adj ⟨i.succ,v⟩ ⟨i.succ,w⟩ ↔
      v.val+1=w.val ∨ w.val+1=v.val := by
  rw [graph,packetGraph_adj_same]
  exact SimpleGraph.pathGraph_adj

 theorem parent_adj {h : ℕ} {R : Type} (H : SimpleGraph R) (parent : Fin h → R)
    (k : Fin h → ℕ) (hk : ∀ i,0<k i) (i : Fin h) (v : R) (w : Fin (k i)) :
    (graph H parent k hk).Adj ⟨0,v⟩ ⟨i.succ,w⟩ ↔ v=parent i ∧ w.val=0 := by
  rw [graph,packetGraph_adj_center]
  change (v=parent i ∧ w=pathFirst (hk i)) ↔ _
  simp only [Fin.ext_iff,pathFirst]

 theorem distinguished_vertex_card {h : ℕ} {V : Type} [Finite V]
    (L₀ : ℕ) (k : Fin h → ℕ) :
    Nat.card (Σ i,Vertex (V ⊕ Fin L₀) k i)=Nat.card V+L₀+∑ i,k i := by
  rw [vertex_card,Nat.card_sum,Nat.card_fin]

 theorem distinguished_old_adj {h : ℕ} {V : Type} (G : SimpleGraph V) (r₀ : V)
    (parent : Fin h → V) (L₀ : ℕ) (k : Fin h → ℕ) (hk : ∀ i,0<k i) (v w : V) :
    (distinguishedGraph G r₀ parent L₀ k hk).Adj ⟨0,.inl v⟩ ⟨0,.inl w⟩ ↔ G.Adj v w := by
  rw [distinguishedGraph,old_adj]
  rfl

 theorem spider_vertex_card {h : ℕ} (L₀ : ℕ) (k : Fin h → ℕ) :
    Nat.card (Σ i,Vertex (Fin (L₀+1)) k i)=1+L₀+∑ i,k i := by
  rw [vertex_card,Nat.card_fin]
  omega
end ExactPath.ClosePendant
