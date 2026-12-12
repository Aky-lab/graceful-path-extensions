import ExactPath.NestedPacketGraph
import ExactPath.NestedPacketPalette

namespace ExactPath.NestedPacket

open scoped BigOperators

universe u
variable {h : ℕ} {V : Fin (h+1) → Type u} {G : ∀ i, SimpleGraph (V i)}
  {a b : Fin (h+1) → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i))

include f in
 theorem total_positive : 0 < ∑ i, (a i + b i) := by
  have hp := (f 0).nonempty
  have hm : a 0 + b 0 ≤ ∑ i, (a i + b i) :=
    Finset.single_le_sum (f := fun i : Fin (h+1) => a i + b i) (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (h+1)))
  omega

/-- The actual nested vertex bijection, cast only to the edge-count convention. -/
def labelingRank : (Σ i, V i) ≃ Fin ((∑ i, (a i + b i)) - 1 + 1) :=
  (vertexRank f).trans (finCongr (by
    rw [← Finset.sum_add_distrib]
    exact (Nat.sub_add_cancel (total_positive f)).symm))

@[simp] theorem labelingRank_val (x : Σ i, V i) :
    (labelingRank f x).val = (vertexRank f x).val := rfl

/-- Internal colors are fixed by the alpha pieces. A permutation independently
assigns the vacant cumulative inner orders to the star bridges. -/
noncomputable def packingPalette (assignment : Fin h ≃ Fin h) :
    PacketEdge V G ≃ Fin ((∑ i, (a i + b i)) - 1) :=
  ((Equiv.sigmaCongrRight fun i => (f i).toAlphaLabeling.colors).sumCongr assignment).trans
    (NestedPacketPalette.paletteEquiv (fun i => a i + b i)
      (fun i => (f i).nonempty))

@[simp] theorem packingPalette_internal (assignment : Fin h ≃ Fin h)
    (i : Fin (h+1)) (e : (G i).edgeSet) :
    (packingPalette f assignment (.inl ⟨i,e⟩)).val =
      innerOrder (fun j => a j + b j) i + ((f i).toAlphaLabeling.colors e).val := rfl

@[simp] theorem packingPalette_bridge (assignment : Fin h ≃ Fin h) (i : Fin h) :
    (packingPalette f assignment (.inr i)).val =
      innerOrder (fun j => a j + b j) (assignment i).castSucc - 1 := rfl

/-- Generic actual nested alpha-piece packing. The only additional geometric
inputs are the prescribed bridge endpoint-distance equations; the vertex and
edge bijections, internal intervals, and global graceful labeling are constructed. -/
noncomputable def gracefulPacking (r : Fin h → V 0) (w : ∀ i : Fin h, V i.succ)
    (assignment : Fin h ≃ Fin h)
    (ports : ∀ i : Fin h,
      Nat.dist (vertexRank f ⟨0,r i⟩).val (vertexRank f ⟨i.succ,w i⟩).val =
        innerOrder (fun j => a j + b j) (assignment i).castSucc) :
    GracefulLabeling (packetGraph V G r w) ((∑ i, (a i + b i)) - 1) :=
  packetGracefulLabeling V G r w (labelingRank f) (packingPalette f assignment)
    (by
      intro i e
      simpa only [labelingRank_val, packingPalette_internal] using internal_length f i e)
    (by
      intro i
      rw [labelingRank_val, labelingRank_val, packingPalette_bridge, ports]
      exact (Nat.sub_add_cancel
        (NestedPacketPalette.inner_positive (fun j => a j + b j)
          (fun j => (f j).nonempty) (assignment i))).symm)

include f in
/-- Treehood comes from the actual star assembly, independently of port equations. -/
 theorem packing_isTree (r : Fin h → V 0) (w : ∀ i : Fin h, V i.succ)
    (trees : ∀ i, (G i).IsTree) : (packetGraph V G r w).IsTree := by
  letI : ∀ i, Finite (V i) := fun i => Finite.of_equiv _ (f i).vertex.symm
  exact packetGraph_isTree V G r w trees

/-- Combined graph-level conclusion, with no whole-target labeling or acyclicity
premise. This also covers a lone alpha piece and arbitrary singleton pieces. -/
 theorem graceful_tree_packing (r : Fin h → V 0) (w : ∀ i : Fin h, V i.succ)
    (assignment : Fin h ≃ Fin h)
    (ports : ∀ i : Fin h,
      Nat.dist (vertexRank f ⟨0,r i⟩).val (vertexRank f ⟨i.succ,w i⟩).val =
        innerOrder (fun j => a j + b j) (assignment i).castSucc)
    (trees : ∀ i, (G i).IsTree) :
    (packetGraph V G r w).IsTree ∧ Graceful (packetGraph V G r w) :=
  ⟨packing_isTree f r w trees,
    ⟨_, ⟨gracefulPacking f r w assignment ports⟩⟩⟩

end ExactPath.NestedPacket
