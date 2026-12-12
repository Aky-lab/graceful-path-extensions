import ExactPath.OrderedSchedulingIndexedTarget

/-! Counted, fuel-bounded branch lookup with a materialized parent table.
Each nonempty iteration charges one parent-table read, one root equality test,
and one loop step. The parent function is an input table oracle: its construction
is not included here. No Lean runtime or bit-complexity assertion is made. -/
namespace ExactPath.OrderedPattern.Scheduling
namespace BranchCost
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]
  {r : V} (E : RootedEdgeEncoding G r)

/-- Exhausted fuel returns none; a successful traversal returns the branch edge. -/
def scan : ℕ → {v : V // v ≠ r} → Option (G.incidenceSet r) × ℕ
  | 0, _ => (none, 0)
  | k+1, a =>
    if h : E.parent a.val = r then
      (some ⟨(E.edge a).val,
        G.edge_mem_incidenceSet_iff.mpr (by simp [RootedEdgeEncoding.edge,h])⟩, 3)
    else
      let rest := scan k ⟨E.parent a.val,h⟩
      (rest.1, rest.2 + 3)

theorem scan_cost (fuel : ℕ) (a : {v : V // v ≠ r}) :
    (scan E fuel a).2 ≤ 3*fuel := by
  induction fuel generalizing a with
  | zero => simp [scan]
  | succ k ih =>
    simp only [scan]
    split_ifs with h
    · omega
    · have hh := ih ⟨E.parent a.val,h⟩; dsimp; omega

theorem scan_correct (fuel : ℕ) (a : {v : V // v ≠ r})
    (h : E.rank a.val < fuel) : (scan E fuel a).1 = some (rootBranch E a) := by
  induction fuel generalizing a with
  | zero => omega
  | succ k ih =>
    rw [scan, rootBranch]
    split_ifs with hp
    · rfl
    · have hlt := E.parent_lt a.val a.property
      exact ih ⟨E.parent a.val,hp⟩ (by change E.rank (E.parent a.val) < k; omega)

theorem rootBranch_incident (a : {v : V // v ≠ r}) (v : V)
    (hv : v ∈ (E.edge a).val) (hn : v ≠ r) :
    rootBranch E a = rootBranch E ⟨v,hn⟩ := by
  have hm : v = E.parent a.val ∨ v = a.val := by
    simpa [RootedEdgeEncoding.edge] using hv
  rcases hm with hm | hm
  · subst v
    rw [rootBranch, dif_neg hn]
  · subst v; rfl

theorem sideFromBits_rootSides (bits : G.incidenceSet r → Bool) :
    RootSides G r (sideFromBits E bits) := by
  intro e f v he hf hv
  have hce : E.edge (childExec E e) = e := by rw [childExec_eq, child_edge]
  have hcf : E.edge (childExec E f) = f := by rw [childExec_eq, child_edge]
  unfold sideFromBits
  rw [rootBranch_incident E (childExec E e) v (by simpa [hce] using he) hv,
    rootBranch_incident E (childExec E f) v (by simpa [hcf] using hf) hv]

section Indexed
variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
  (hH : H.IsTree) (root : Fin n)

theorem ancestorCount_le (v : Fin n) : ancestorCount H root hH v ≤ n := by
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem computedRank_le (v : Fin n) : computedRank H hH root v ≤ n*n+n := by
  unfold computedRank
  split_ifs with hv
  · omega
  · have hc := ancestorCount_le H hH root v
    have hm := Nat.mul_le_mul_left n hc
    have hi := v.isLt
    omega

/-- A uniform fuel supply for the actual indexed encoding's rank witness. -/
def indexedFuel (n : ℕ) : ℕ := n*n+n+1

theorem indexed_scan_correct (a : {v : Fin n // v ≠ root}) :
    (scan (computedEncoding H hH root) (indexedFuel n) a).1 =
      some (rootBranch (computedEncoding H hH root) a) := by
  apply scan_correct
  have h := computedRank_le H hH root a.val
  change computedRank H hH root a.val < n*n+n+1
  omega

theorem indexed_scan_cost (a : {v : Fin n // v ≠ root}) :
    (scan (computedEncoding H hH root) (indexedFuel n) a).2 ≤ 3*(n*n+n+1) :=
  scan_cost _ _ _
end Indexed
end BranchCost
end ExactPath.OrderedPattern.Scheduling
