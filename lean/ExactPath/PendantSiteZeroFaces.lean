import ExactPath.PendantSiteThreshold

/-! Zero-length pendant paths are omitted, rather than replaced by seed leaves.
A finite maximum over the active-site subsets gives one threshold on all
nonnegative length vectors, including every boundary face. -/
namespace ExactPath.PendantSites
open scoped BigOperators
variable {V I : Type} (G : SimpleGraph V) (parent : I → V)

noncomputable def active [Fintype I] (L : I → ℕ) : Finset I :=
  Finset.univ.filter (fun i=>0<L i)

@[simp] theorem mem_active [Fintype I] (L : I → ℕ) (i : I) :
    i∈active L ↔ 0<L i := by
  classical
  simp [active]

/-- Literal pendant graph: only positive-length arms have a tip; each such tip
is attached to its named old parent through exactly `L i` edges. -/
noncomputable def graph [Fintype I] (L : I → ℕ) :=
  positiveGraph G (fun i : active L=>parent i.val) (fun i=>L i.val)

 theorem active_sum [Fintype I] (L : I → ℕ) :
    (∑ i : active L,L i.val)=∑ i,L i := by
  classical
  rw [← Finset.sum_subtype (active L) (fun i=>Iff.rfl) L]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hz : ¬0<L i := by simpa using hi
  omega

 theorem graph_isTree [Finite V] [Fintype I] (hG : G.IsTree) (L : I → ℕ) :
    (graph G parent L).IsTree :=
  ComponentSubdivision.isTree _ _ _ (host_isTree _ _ hG)

/-- In fact four, rather than merely three, named pendant paths may have
arbitrary independent nonnegative lengths. The bound depends on the fixed
host and ports, not on the particular active subset or length ratios. -/
theorem pendant_threshold [Finite V] [Fintype I]
    (hG : G.IsTree) (hI : Nat.card I≤4) :
    ∃ N : ℕ,∀ L : I → ℕ,N≤∑ i,L i → Alpha (graph G parent L) := by
  classical
  have hex : ∀ S : Finset I,∃ N : ℕ,∀ L : S → ℕ,
      (∀ i,0<L i) → N≤∑ i,L i → Alpha (positiveGraph G (fun i:S=>parent i.val) L) := by
    intro S
    apply positive_pendant_threshold _ _ hG
    exact (Nat.card_le_card_of_injective (fun i:S=>i.val) Subtype.val_injective).trans hI
  choose N hN using hex
  refine ⟨Finset.univ.sup N,?_⟩
  intro L hL
  apply hN (active L) (fun i=>L i.val)
  · intro i
    exact (mem_active L i.val).mp i.property
  · rw [active_sum]
    exact (Finset.le_sup (Finset.mem_univ (active L))).trans hL

/-- The three-path conclusion stated in the historical comparable-extension
note, now with every zero-length face included in the literal target. -/
theorem three_pendant_threshold [Finite V] (hG : G.IsTree) (p : Fin 3 → V) :
    ∃ N : ℕ,∀ L : Fin 3 → ℕ,N≤∑ i,L i → Alpha (graph G p L) :=
  pendant_threshold G p hG (by simp)

end ExactPath.PendantSites
