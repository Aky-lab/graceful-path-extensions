import ExactPath.ClosePendantPacking
import ExactPath.ClosePendantPreparation

/-! The two quantitative close-path refinements, on literal graph constructions.
No bound below depends on the number of arms. -/
namespace ExactPath.ClosePendant
open NestedPacket
open scoped BigOperators

/-- One actual pendant path is included in the core. All other arms are still
separately indexed and attach at arbitrary original vertices. -/
def distinguishedGraph {h : ℕ} {V : Type} (G : SimpleGraph V) (r₀ : V)
    (parent : Fin h → V) (L₀ : ℕ) (k : Fin h → ℕ) (hk : ∀ i,0<k i) :=
  graph (pendantGraph G r₀ L₀) (fun i => Sum.inl (parent i)) k hk

/-- The distinguished first pendant path has no upper length bound. The
remaining arbitrarily many paths need only occupy one common close interval.
The original core need not have an alpha labeling. -/
theorem unbounded_first_path {h : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) (r₀ : V) (parent : Fin h → V)
    (L₀ L Δ : ℕ) (k : Fin h → ℕ) (hkpos : ∀ i,0<k i)
    (hL₀ : 100*(Δ+UniformTailSeed.c (Fintype.card V)+1)≤L₀)
    (hL : 100*(Δ+UniformTailSeed.c (Fintype.card V)+1)≤L)
    (hk : ∀ i,L≤k i ∧ k i≤L+Δ) :
    (distinguishedGraph G r₀ parent L₀ k hkpos).IsTree ∧
    Graceful (distinguishedGraph G r₀ parent L₀ k hkpos) := by
  obtain ⟨m,F,hF⟩ := exists_prepared_core G hG r₀ Δ L₀ hL₀
  constructor
  · exact graph_isTree _ _ _ _ (pendantGraph_isTree G r₀ L₀ hG)
  · apply graceful_of_alpha_inward_room F (fun i => Sum.inl (parent i)) k hkpos L Δ hk
    · intro i; have := (hF (parent i)).1; dsimp [budget]; omega
    · intro i; have := (hF (parent i)).2; dsimp [budget]; omega

/-- Ratio form of the first-path refinement: only the remaining arms have
ratio at most 201/200. The first arm may be arbitrarily longer. -/
theorem unbounded_first_ratio_201_200 {h : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) (r₀ : V) (parent : Fin h → V)
    (L₀ L : ℕ) (k : Fin h → ℕ) (hkpos : ∀ i,0<k i)
    (hL₀ : L≤L₀) (hL : 200*(UniformTailSeed.c (Fintype.card V)+1)≤L)
    (hk : ∀ i,L≤k i ∧ 200*k i≤201*L) :
    (distinguishedGraph G r₀ parent L₀ k hkpos).IsTree ∧
    Graceful (distinguishedGraph G r₀ parent L₀ k hkpos) := by
  have hb : 100*(L/200+UniformTailSeed.c (Fintype.card V)+1)≤L := by omega
  apply unbounded_first_path G hG r₀ parent L₀ L (L/200) k hkpos
    (hb.trans hL₀) hb
  intro i
  have hh := hk i
  exact ⟨hh.1,by omega⟩

/-- A spider with one named first leg and arbitrarily many remaining legs.
Its center is position zero of the first leg; every length counts edges. -/
def spiderGraph {h : ℕ} (L₀ : ℕ) (k : Fin h → ℕ) (hk : ∀ i,0<k i) :=
  graph (SimpleGraph.pathGraph (L₀+1)) (fun _ => pathFirst (by omega)) k hk

/-- Explicit close-length spider bound, including all parities and an
unbounded number of arms. Even the first leg needs no upper bound. -/
theorem spider_explicit_bound {h : ℕ} (L₀ L Δ : ℕ) (k : Fin h → ℕ)
    (hkpos : ∀ i,0<k i) (hL : 88*Δ+26≤L) (hL₀ : L≤L₀)
    (hk : ∀ i,L≤k i ∧ k i≤L+Δ) :
    (spiderGraph L₀ k hkpos).IsTree ∧ Graceful (spiderGraph L₀ k hkpos) := by
  have hv : budget Δ<((L₀+1)/2+1)/2 := by dsimp [budget]; omega
  obtain ⟨hpos,F,hs,hw,hi⟩ := exists_path_endpoint (L₀+1) (budget Δ) true false hv
  have hin : inwardIndex (F.vertex (pathFirst hpos))=budget Δ := by
    unfold inwardIndex
    rw [hw,hi]
    simp only [Bool.false_eq_true,if_false]
    dsimp [budget] at *
    omega
  constructor
  · exact graph_isTree _ _ _ _ (pathGraph_isTree _ (by omega))
  · apply graceful_of_inward_room F (fun _ => pathFirst hpos) k hkpos L Δ hk
    · intro i; rw [hin]
    · intro i; rw [hin]; dsimp [budget]; omega
end ExactPath.ClosePendant
