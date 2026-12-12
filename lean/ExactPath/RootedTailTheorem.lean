import ExactPath.RootedTreeInduction
import ExactPath.TailSeedBasics
import ExactPath.LeafTailSeed

/-! Self-contained alpha seeds and eventual pendant paths for arbitrary finite trees. -/
namespace ExactPath
universe u

/-- Every finite tree, at every prescribed vertex, has an actual alpha-labeled
extension by one nonempty pendant path. No gracefulness assumption on the old
tree and no external subdivision theorem are required. -/
theorem exists_alpha_tail_seed {V : Type u} [Finite V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) : HasAlphaTail G r := by
  classical
  letI := Fintype.ofFinite V
  apply rooted_tree_leaf_induction (fun _ G r => HasAlphaTail G r)
    (fun _ _ i _ h => h.of_iso i)
    (fun _ _ _ H r => hasAlphaTail_singleton H r) ?_ G r hG
  intro W _ H root a _ hseed
  obtain ⟨l,hl,n,⟨f⟩⟩ := hseed
  have h := exists_alpha_tail_after_leaf H root a l hl f
  have hp : SimpleGraph.pathGraph 1 = (⊥ : SimpleGraph (Fin 1)) := by
    ext x y
    simp only [SimpleGraph.pathGraph_adj, SimpleGraph.bot_adj, iff_false]
    have := x.isLt
    have := y.isLt
    omega
  rw [hp] at h
  exact h

/-- At a prescribed vertex of any finite tree, all sufficiently long pendant
paths are alpha labelable, for both parities of the added length. -/
theorem alpha_pendant_eventually {V : Type u} [Finite V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) :
    ∃ L, ∀ l, L≤l → Alpha (pendantGraph G r l) :=
  (exists_alpha_tail_seed G r hG).eventually

end ExactPath
