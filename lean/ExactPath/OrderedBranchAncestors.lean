import ExactPath.OrderedBranchTree

namespace ExactPath

/-- Chronological edge widths and their ancestor incidence at each distal
port. The root has no ancestor edges. A newly attached edge is an ancestor
of its own distal tip, and no previously existing tip. -/
structure OrderedBranchHistory where
  widths : List ℕ
  ancestor : ℕ → List Bool
  aligned : ∀ i, widths.length = (ancestor i).length

/-- Select precisely the earlier edges not ancestral to the selected port. -/
def OrderedBranchHistory.nonancestors (H : OrderedBranchHistory) (i : ℕ) : List ℕ :=
  (H.widths.zip (H.ancestor i)).filterMap (fun p => if p.2 then none else some p.1)

def OrderedBranchHistory.attach (H : OrderedBranchHistory) (s : OrderedBranchStep) :
    OrderedBranchHistory where
  widths := H.widths ++ [s.width]
  ancestor := fun i => match i with
    | 0 => H.ancestor s.parent ++ [true]
    | n+1 => H.ancestor n ++ [false]
  aligned := by intro i; cases i <;> simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] <;> apply H.aligned

/-- The numeric recurrence used by the labeling theorem is derived from
ancestor incidence, rather than assumed as a port equation. -/
theorem orderedBranch_nonancestors_attach (H : OrderedBranchHistory) (s : OrderedBranchStep) :
    (H.attach s).nonancestors = orderedBranchEarlier H.nonancestors s := by
  funext i
  cases i with
  | zero =>
    change ((H.widths ++ [s.width]).zip (H.ancestor s.parent ++ [true])).filterMap _ = _
    rw [List.zip_append (H.aligned s.parent), List.filterMap_append]
    simp [orderedBranchEarlier, OrderedBranchHistory.nonancestors]
  | succ i =>
    change ((H.widths ++ [s.width]).zip (H.ancestor i ++ [false])).filterMap _ = _
    rw [List.zip_append (H.aligned i), List.filterMap_append]
    simp [orderedBranchEarlier, OrderedBranchHistory.nonancestors]

/-- Ancestor-based formulation of the strict inequalities in chronological
parent-before-child order. There is no constraint on branching degree. -/
def OrderedBranchHistory.admissible : OrderedBranchHistory → List OrderedBranchStep → Prop
  | _, [] => True
  | H, s::ss => (H.nonancestors s.parent).sum < s.width ∧ (H.attach s).admissible ss

theorem orderedBranch_admissible_iff (H : OrderedBranchHistory) (ss : List OrderedBranchStep) :
    H.admissible ss ↔ OrderedBranchAdmissible H.nonancestors ss := by
  induction ss generalizing H with
  | nil => rfl
  | cons s ss ih =>
    simp only [OrderedBranchHistory.admissible, OrderedBranchAdmissible]
    rw [ih, orderedBranch_nonancestors_attach]

/-- On the right the central edge is ancestral only to its distal port.
All unused ports designate the root, where it is a nonancestor. -/
def orderedBranchRightHistory (a : ℕ) : OrderedBranchHistory where
  widths := [a]
  ancestor := fun i => match i with | 0 => [true] | _+1 => [false]
  aligned := by intro i; cases i <;> rfl

/-- Left-side history starts empty: right-side edges never enter its sums. -/
def orderedBranchLeftHistory : OrderedBranchHistory where
  widths := []
  ancestor := fun _ => []
  aligned := by intro; rfl

@[simp] theorem orderedBranchRightHistory_nonancestors (a : ℕ) :
    (orderedBranchRightHistory a).nonancestors = orderedBranchRightEarlier a := by
  funext i
  cases i <;> rfl

@[simp] theorem orderedBranchLeftHistory_nonancestors :
    orderedBranchLeftHistory.nonancestors = fun _ => [] := rfl

/-- Exact finite construction stated directly with ancestor-filtered width
sums and actual path target. The distinguished edge has odd length; all other
edge paths have even length. The output cut is half the vertex order. -/
theorem orderedBranch_ancestor_balanced_alpha (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep)
    (hr : (orderedBranchRightHistory a).admissible right)
    (hl : orderedBranchLeftHistory.admissible left) :
    ∃ F : AlphaLabeling (orderedBranchTree a ha right left).graph
      (2*(a+orderedBranchWidth right+orderedBranchWidth left)-1),
      F.cut = a+orderedBranchWidth right+orderedBranchWidth left := by
  apply orderedBranchTree_balanced_alpha a ha right left
  · simpa using (orderedBranch_admissible_iff _ _).mp hr
  · simpa using (orderedBranch_admissible_iff _ _).mp hl

end ExactPath
