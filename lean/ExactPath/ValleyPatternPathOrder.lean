import ExactPath.ValleyPatternPathContraction

/-! # Source order of the contracted actual spine -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (K : Set (Sym2 V))
variable (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)
attribute [local instance] Classical.propDecidable

/-- The actual number of retained source edges before an original position. -/
noncomputable def retainedRank {a b : V} (p : G.Walk a b) (i : ℕ) : ℕ :=
  ((p.edges.take i).filter (fun e => decide (e ∈ K))).length

/-- The original component at every path position is exactly the vertex at
the corresponding retained-edge rank, not merely some quotient-path vertex. -/
theorem contractWalk_getVert {a b : V} (p : G.Walk a b) (i : ℕ) :
    (contractWalk G K hG hK p).getVert (retainedRank G K p i) =
      componentOf G K (p.getVert i) := by
  induction p generalizing i with
  | nil => simp [contractWalk,retainedRank]
  | @cons a v b h p ih =>
    cases i with
    | zero => simp [retainedRank,contractWalk]
    | succ i =>
      by_cases hk : s(a,v) ∈ K
      · simpa [contractWalk,hk,retainedRank,SimpleGraph.Walk.edges_cons] using ih i
      · simpa [contractWalk,hk,retainedRank,SimpleGraph.Walk.edges_cons] using ih i

/-- Contraction removes repeated adjacent components while preserving the
actual left-to-right vertex order. -/
theorem contractWalk_support_sublist {a b : V} (p : G.Walk a b) :
    (contractWalk G K hG hK p).support.Sublist (p.support.map (componentOf G K)) := by
  induction p with
  | nil => simp [contractWalk]
  | @cons a v b h p ih =>
    by_cases hk : s(a,v) ∈ K
    · simpa [contractWalk,hk] using ih.cons₂ (componentOf G K a)
    · simpa [contractWalk,hk] using ih.cons (componentOf G K a)

/-- Counting retained edges computes the quotient length exactly. -/
theorem contractWalk_length {a b : V} (p : G.Walk a b) :
    (contractWalk G K hG hK p).length = retainedRank G K p p.length := by
  rw [← SimpleGraph.Walk.length_edges,contractWalk_edges,List.length_map]
  unfold retainedRank
  have he : p.edges.take p.length = p.edges := by
    rw [← SimpleGraph.Walk.length_edges p]
    exact List.take_length
  rw [he]

theorem retainedRank_monotone {a b : V} (p : G.Walk a b) :
    Monotone (retainedRank G K p) := by
  intro i j hij
  exact ((List.take_sublist_take_left hij).filter (fun e => decide (e ∈ K))).length_le

 theorem retainedRank_le_length {a b : V} (p : G.Walk a b) {i : ℕ} (hi : i ≤ p.length) :
    retainedRank G K p i ≤ (contractWalk G K hG hK p).length := by
  rw [contractWalk_length]
  exact retainedRank_monotone G K p hi

include hG hK in
/-- Distinct surviving source components retain their strict original order. -/
theorem retainedRank_strict {a b : V} (p : G.Walk a b) {i j : ℕ} (hij : i < j)
    (hne : componentOf G K (p.getVert i) ≠ componentOf G K (p.getVert j)) :
    retainedRank G K p i < retainedRank G K p j := by
  have hm := retainedRank_monotone G K p (Nat.le_of_lt hij)
  have hn : retainedRank G K p i ≠ retainedRank G K p j := by
    intro he
    apply hne
    rw [← contractWalk_getVert G K hG hK p i,← contractWalk_getVert G K hG hK p j,he]
  omega

end ExactPath.ValleyPattern
