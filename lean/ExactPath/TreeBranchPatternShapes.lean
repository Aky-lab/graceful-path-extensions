import ExactPath.TreeBranchPatternPath
import ExactPath.TreeBranchPatternDegrees

/-! # Actual small-leaf junction classification

The no-junction alternative includes a full path isomorphism. Junction
alternatives identify original vertices and, in the six-edge/five-leaf case,
the original edge joining them. Canonical spider and double-junction path
reassembly is a separate remaining step; it is not assumed here.
-/
namespace ExactPath.TreeBranchPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

 theorem four_leaf_path_or_junctions (hG : G.IsTree)
    (hL : Nat.card (Leaves G) ≤ 4) :
    (∃ n : ℕ, 0 < n ∧ Nonempty (SimpleGraph.pathGraph n ≃g G)) ∨
    (∃ c, (G.degree c = 3 ∨ G.degree c = 4) ∧ ∀ v, v ≠ c → G.degree v ≤ 2) ∨
    (∃ a b, a ≠ b ∧ G.degree a = 3 ∧ G.degree b = 3 ∧
      ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2) := by
  classical
  by_cases hs : Subsingleton V
  · letI := hs
    left
    exact exists_pathGraph_iso_of_degree_le_two G hG (fun v => by simp)
  · letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hs
    rcases four_leaf_degree_patterns G hG hL with hp | hc | hd
    · exact Or.inl (exists_pathGraph_iso_of_degree_le_two G hG hp)
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hd)

/-- Five actual leaves and at most six actual edges force either one degree-five
junction, or adjacent original degree-three and degree-four junctions, with all
other vertices leaves. -/
theorem five_leaf_six_edge_junctions (hG : G.IsTree)
    (hL : Nat.card (Leaves G) = 5) (hE : G.edgeFinset.card ≤ 6) :
    (∃ c, G.degree c = 5 ∧ ∀ v, v ≠ c → G.degree v ≤ 2) ∨
    (∃ a b, a ≠ b ∧ G.Adj a b ∧ G.degree a = 3 ∧ G.degree b = 4 ∧
      ∀ v, v ≠ a → v ≠ b → G.degree v = 1) := by
  classical
  have hn : Nontrivial V := by
    by_contra hh
    haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hh
    have he : IsEmpty (Leaves G) := ⟨by
      rintro ⟨v,hv⟩
      have hd := (isLeaf_iff_degree G v).mp hv
      simp at hd⟩
    letI := he
    simp at hL
  letI := hn
  rcases five_leaf_six_edge_degree_patterns G hG hL hE with hc | ⟨a,b,hab,ha,hb,hr⟩
  · exact Or.inl hc
  · exact Or.inr ⟨a,b,hab,junctions_adj_of_other_vertices_leaves G hG a b hab hr,ha,hb,hr⟩

end ExactPath.TreeBranchPattern
