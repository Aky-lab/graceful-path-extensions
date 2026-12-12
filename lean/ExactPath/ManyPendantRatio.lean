import ExactPath.ManyConnectorRatio

/-! The literal unbounded pendant-path specialization of the uniform catalogue
ratio theorem. Singleton peripheral components are the new pendant tips. -/
namespace ExactPath
open scoped BigOperators

/-- `h+1` named pendant arms on one unchanged core. Each positive `L` is the
number of new vertices and edges in that arm; repeated old ports are allowed. -/
def batchPendantGraph {V : Type} {h : ℕ} (G : SimpleGraph V)
    (r₀ : V) (r : Fin h → V) (L₀ : ℕ) (L : Fin h → ℕ) :=
  starConnectorGraph G (⊥ : SimpleGraph Unit) (fun _=> (⊥ : SimpleGraph Unit))
    r₀ () r (fun _=>()) (L₀-1) (fun i=>L i-1)

 theorem batch_pendant_ratio {V : Type} [Finite V] {h : ℕ}
    (G : SimpleGraph V) (hG : G.IsTree) (r₀ : V) (r : Fin h → V)
    (L₀ : ℕ) (L : Fin h → ℕ) (short : ℕ)
    (h₀ : short≤L₀ ∧ 200*L₀≤201*short)
    (hL : ∀ i,short≤L i ∧ 200*L i≤201*short)
    (hshort : 2*manyConnectorBound (Nat.card V)≤short) :
    (batchPendantGraph G r₀ r L₀ L).IsTree ∧ Graceful (batchPendantGraph G r₀ r L₀ L) := by
  have hv : 1≤Nat.card V := Nat.card_pos_iff.mpr ⟨⟨r₀⟩,inferInstance⟩
  exact many_connector_ratio G (⊥ : SimpleGraph Unit) (fun _=> (⊥ : SimpleGraph Unit))
    r₀ () r (fun _=>()) (Nat.card V) L₀ L short hG
    SimpleGraph.IsTree.of_subsingleton (fun _=>SimpleGraph.IsTree.of_subsingleton)
    (le_refl _) (by simpa using hv) (fun _=>by simpa using hv) h₀ hL hshort

 theorem batch_pendant_vertex_card {V : Type} [Fintype V] {h : ℕ}
    (L₀ : ℕ) (L : Fin h → ℕ) (h₀ : 0<L₀) (hL : ∀ i,0<L i) :
    Fintype.card (Σ i,StarConnectorVertex V Unit (fun _ : Fin h=>Unit)
      (L₀-1) (fun i=>L i-1) i)=Fintype.card V+L₀+∑ i,L i := by
  rw [starConnectorVertex_card]
  simp only [Fintype.card_unique]
  have hz : Fintype.card V+1+(L₀-1)=Fintype.card V+L₀ := by omega
  rw [hz]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have := hL i
  omega

end ExactPath
