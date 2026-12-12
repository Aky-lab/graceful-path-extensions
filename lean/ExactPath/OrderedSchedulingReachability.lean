import ExactPath.OrderedSchedulingRootSearch

/-! # Computable bounded reachability on finite adjacency data -/
namespace ExactPath.OrderedPattern.Scheduling
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cached backwards breadth expansion, one finite vertex set per round. -/
def reachSet (target : V) : ℕ → Finset V
  | 0 => {target}
  | n+1 => let old := reachSet target n
    old ∪ univ.filter (fun v => ∃ w ∈ old, G.Adj v w)

theorem reachSet_step (r : V) (n : ℕ) : reachSet G r n ⊆ reachSet G r (n+1) := by
  intro v hv; exact mem_union_left _ hv

theorem reachSet_mono (r : V) : Monotone (reachSet G r) :=
  monotone_nat_of_le_succ (reachSet_step G r)

theorem reachSet_sound (r : V) (n : ℕ) {v : V} (h : v ∈ reachSet G r n) : G.Reachable v r := by
  induction n generalizing v with
  | zero => have : v = r := by simpa [reachSet] using h
            subst v; exact .refl _
  | succ n ih =>
    rcases mem_union.mp h with h | h
    · exact ih h
    · obtain ⟨w,hw,hadj⟩ := (mem_filter.mp h).2
      exact hadj.reachable.trans (ih hw)

theorem walk_mem_reachSet {u v : V} (p : G.Walk u v) : u ∈ reachSet G v p.length := by
  induction p with
  | nil => simp [reachSet]
  | @cons u w v hadj p ih =>
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, w, ih, hadj⟩)

def reachableBool (u v : V) : Bool := decide (u ∈ reachSet G v (Fintype.card V))

theorem reachableBool_iff (u v : V) : reachableBool G u v = true ↔ G.Reachable u v := by
  simp only [reachableBool, decide_eq_true_eq]
  constructor
  · exact reachSet_sound G v _
  · intro h
    obtain ⟨p,hp⟩ := h.exists_isPath
    exact reachSet_mono G v hp.length_lt.le (walk_mem_reachSet G p)

end ExactPath.OrderedPattern.Scheduling
