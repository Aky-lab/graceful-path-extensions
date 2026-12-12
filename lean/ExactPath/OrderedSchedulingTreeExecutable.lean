import ExactPath.OrderedSchedulingFiniteSides
import ExactPath.OrderedSchedulingExecutable
import Mathlib.Data.Fintype.Inv

/-! # Exact rational checks on concrete rooted trees
The tree is supplied by its finite adjacency and terminating parent encoding.
Ancestry decisions are computed by following parents, not supplied as oracles.
No total edge orders are enumerated.
-/
namespace ExactPath.OrderedPattern.Scheduling
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]
  {r : V} (E : RootedEdgeEncoding G r)

/-- A computable inverse to the actual incoming-edge bijection. -/
def childExec (e : G.edgeSet) : {v : V // v ≠ r} :=
  Fintype.bijInv ⟨E.edge_injective, E.edge_surjective⟩ e

theorem childExec_eq (e : G.edgeSet) : childExec E e = child E e := by
  apply E.edge_injective
  rw [child_edge]
  exact Fintype.rightInverse_bijInv ⟨E.edge_injective, E.edge_surjective⟩ e

/-- Parent-chain ancestry, terminating at a strictly decreasing natural rank. -/
def ancestorBool (a : {v : V // v ≠ r}) (v : V) : Bool :=
  if h : a.val = v then true
  else if hv : v = r then false
  else ancestorBool a (E.parent v)
termination_by E.rank v
decreasing_by exact E.parent_lt v hv

theorem ancestorBool_iff (a : {v : V // v ≠ r}) (v : V) :
    ancestorBool E a v = true ↔ E.Ancestor a.val v := by
  rw [ancestorBool]
  split_ifs with he hv
  · subst v; exact ⟨fun _ => .refl, fun _ => rfl⟩
  · subst v
    simp only [Bool.false_eq_true, false_iff]
    exact nonroot_not_ancestor_root E a
  · rw [ancestorBool_iff a (E.parent v), rooted_ancestor_parent E he]
    simp [hv]
termination_by E.rank v
decreasing_by exact E.parent_lt v hv

instance jobDecidableEq (side : G.edgeSet → Bool) (b : Bool) : DecidableEq (Job G side b) :=
  fun x y => decidable_of_iff (x.edge = y.edge) ⟨fun h => Job.ext _ _ h, fun h => congrArg Job.edge h⟩

instance jobDecidableLE (side : G.edgeSet → Bool) (b : Bool) :
    @DecidableLE (Job G side b) (jobOrder E side b).toLE := fun x y =>
  decidable_of_iff (ancestorBool E (childExec E x.edge) (childExec E y.edge).val = true) (by
    rw [ancestorBool_iff, childExec_eq, childExec_eq]
    rfl)

def sideMarginCheck (side : G.edgeSet → Bool) (p : G.edgeSet → ℚ) (eta : ℚ)
    (b : Bool) : Bool := by
  letI := jobOrder E side b
  letI := jobDecidableLE E side b
  exact Executable.marginCheck (α := Job G side b) (fun j => p j.edge) eta

def sidePacketCheck (side : G.edgeSet → Bool) (a : G.edgeSet → ℕ) (b : Bool) : Bool := by
  letI := jobOrder E side b
  letI := jobDecidableLE E side b
  exact Executable.packetCheck (α := Job G side b) (fun j => a j.edge)

/-- An executable target-only checker for a specified root and side assignment. -/
def treeMarginCheck (side : G.edgeSet → Bool) (p : G.edgeSet → ℚ) (eta : ℚ) : Bool :=
  sideMarginCheck E side p eta false && sideMarginCheck E side p eta true

def treePacketCheck (side : G.edgeSet → Bool) (a : G.edgeSet → ℕ) : Bool :=
  sidePacketCheck E side a false && sidePacketCheck E side a true

 theorem treeMarginCheck_iff (side : G.edgeSet → Bool) (p : G.edgeSet → ℚ) (eta : ℚ) :
    treeMarginCheck E side p eta = true ↔ MarginTest E side (fun e => (p e : ℝ)) eta := by
  simp only [treeMarginCheck, Bool.and_eq_true, sideMarginCheck, Executable.marginCheck_iff]
  constructor
  · rintro ⟨h0,h1⟩ b; cases b <;> assumption
  · intro h; exact ⟨h false,h true⟩

 theorem treePacketCheck_iff (side : G.edgeSet → Bool) (a : G.edgeSet → ℕ) :
    treePacketCheck E side a = true ↔ PacketTest E side a := by
  simp only [treePacketCheck, Bool.and_eq_true, sidePacketCheck, Executable.packetCheck_iff]
  constructor
  · rintro ⟨h0,h1⟩ b; cases b <;> assumption
  · intro h; exact ⟨h false,h true⟩

/-- Soundness and completeness of the executable rational test against actual
rooted side/rank Data, with no order supplied or enumerated. -/
theorem treeMarginCheck_iff_data (side : G.edgeSet → Bool) (hs : RootSides G r side)
    (p : G.edgeSet → ℚ) (hp : ∀ e, 0 < p e) (eta : ℚ) (heta : 0 < 1 + eta) :
    treeMarginCheck E side p eta = true ↔
      ∃ D : Data G, D.root = r ∧ D.side = side ∧
        D.RelativeMargin eta (fun e => (p e : ℝ)) := by
  rw [treeMarginCheck_iff, exists_data_margin_iff_test E side hs]
  · intro e; exact_mod_cast hp e
  · exact_mod_cast heta

 theorem treePacketCheck_iff_data (side : G.edgeSet → Bool) (hs : RootSides G r side)
    (a : G.edgeSet → ℕ) (ha : ∀ e, 0 < a e) :
    treePacketCheck E side a = true ↔
      ∃ D : Data G, D.root = r ∧ D.side = side ∧ PacketMargin D a := by
  rw [treePacketCheck_iff, exists_data_packet_iff_test E side hs a ha]

end ExactPath.OrderedPattern.Scheduling
