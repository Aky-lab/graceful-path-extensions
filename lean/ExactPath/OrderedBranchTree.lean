import ExactPath.OrderedBranchJoin

namespace ExactPath

/-- An actual tree target with persistent root and most-recent-first distal
ports. Unused port numbers designate the root, so every parent choice is an
existing vertex, never an internal vertex of an edge path. -/
structure OrderedBranchTarget where
  V : Type
  graph : SimpleGraph V
  root : V
  tip : ℕ → V

/-- Each step replaces a rooted edge by an actual path of `2*width` edges.
The parent number is a previously created distal port (or the root). -/
structure OrderedBranchStep where
  width : ℕ
  positive : 0 < width
  parent : ℕ

def OrderedBranchTarget.attach (T : OrderedBranchTarget) (s : OrderedBranchStep) :
    OrderedBranchTarget where
  V := T.V ⊕ Fin (2*s.width)
  graph := bridgeGraph T.graph (SimpleGraph.pathGraph (2*s.width))
    (T.tip s.parent) (pathFirst (by have := s.positive; omega))
  root := .inl T.root
  tip := fun i => match i with
    | 0 => .inr (pathLast (by have := s.positive; omega))
    | n+1 => .inl (T.tip n)

/-- All left branches start at the original root, not a right-side vertex. -/
def OrderedBranchTarget.reset (T : OrderedBranchTarget) : OrderedBranchTarget :=
  { T with tip := fun _ => T.root }

def OrderedBranchTarget.grow : OrderedBranchTarget → List OrderedBranchStep → OrderedBranchTarget
  | T, [] => T
  | T, s::ss => (T.attach s).grow ss

def orderedBranchWidth : List OrderedBranchStep → ℕ
  | [] => 0
  | s::ss => s.width + orderedBranchWidth ss

/-- Earlier nonancestor width lists. A new distal port inherits precisely
its parent's excluded-edge list; each older port gains the newly created
edge, which cannot be its ancestor. This is a purely combinatorial recursion,
independent of any labeling, indices or port equations. -/
def orderedBranchEarlier (O : ℕ → List ℕ) (s : OrderedBranchStep) : ℕ → List ℕ
  | 0 => O s.parent
  | n+1 => O n ++ [s.width]

/-- The strict finite width inequalities, evaluated in parent-before-child
order. The lists contain only earlier edges which are not ancestors. -/
def OrderedBranchAdmissible : (ℕ → List ℕ) → List OrderedBranchStep → Prop
  | _, [] => True
  | O, s::ss => (O s.parent).sum < s.width ∧
      OrderedBranchAdmissible (orderedBranchEarlier O s) ss

/-- Append all right-side edge paths, retaining an exact balanced palette
and the root's index. Only numeric nonancestor-width inequalities are inputs. -/
theorem orderedBranch_grow_right (T : OrderedBranchTarget) (a : ℕ)
    (f : AlphaIndexing T.graph a a) (O : ℕ → List ℕ)
    (hO : ∀ i, classDeficit (f.vertex (T.tip i)) ≤ (O i).sum)
    (ss : List OrderedBranchStep) (hs : OrderedBranchAdmissible O ss) :
    ∃ F : AlphaIndexing (T.grow ss).graph (a+orderedBranchWidth ss) (a+orderedBranchWidth ss),
      classIndex (F.vertex (T.grow ss).root) = classIndex (f.vertex T.root) := by
  induction ss generalizing T a O with
  | nil => exact ⟨f, rfl⟩
  | cons s ss ih =>
    obtain ⟨g, hi, hd, ht⟩ := orderedBranch_append f (T.tip s.parent) s.positive
      (lt_of_le_of_lt (hO s.parent) hs.1)
    have hg : ∀ i, classDeficit (g.vertex ((T.attach s).tip i)) ≤
        (orderedBranchEarlier O s i).sum := by
      intro i
      cases i with
      | zero => exact ht.trans_le (hO s.parent)
      | succ i =>
        change classDeficit (g.vertex (.inl (T.tip i))) ≤ (O i ++ [s.width]).sum
        rw [hd]
        simpa using Nat.add_le_add_right (hO i) s.width
    obtain ⟨F, hF⟩ := ih (T.attach s) (a+s.width) g (orderedBranchEarlier O s) hg hs.2
    have eqw : a + orderedBranchWidth (s::ss) = (a+s.width)+orderedBranchWidth ss := by
      simp [orderedBranchWidth, Nat.add_assoc]
    rw [eqw]
    exact ⟨F, hF.trans (hi T.root)⟩

/-- The symmetric left-side construction uses indices, and prepends each
packet to both class intervals. It has no dependence on right-side widths. -/
theorem orderedBranch_grow_left (T : OrderedBranchTarget) (a : ℕ)
    (f : AlphaIndexing T.graph a a) (O : ℕ → List ℕ)
    (hO : ∀ i, classIndex (f.vertex (T.tip i)) ≤ (O i).sum)
    (ss : List OrderedBranchStep) (hs : OrderedBranchAdmissible O ss) :
    Nonempty (AlphaIndexing (T.grow ss).graph
      (a+orderedBranchWidth ss) (a+orderedBranchWidth ss)) := by
  induction ss generalizing T a O with
  | nil => exact ⟨f⟩
  | cons s ss ih =>
    obtain ⟨g, _, hi, ht⟩ := orderedBranch_prepend f (T.tip s.parent) s.positive
      (lt_of_le_of_lt (hO s.parent) hs.1)
    have hg : ∀ i, classIndex (g.vertex ((T.attach s).tip i)) ≤
        (orderedBranchEarlier O s i).sum := by
      intro i
      cases i with
      | zero => exact ht.trans_le (hO s.parent)
      | succ i =>
        change classIndex (g.vertex (.inl (T.tip i))) ≤ (O i ++ [s.width]).sum
        rw [hi]
        simpa using Nat.add_le_add_right (hO i) s.width
    have h := ih (T.attach s) (a+s.width) g (orderedBranchEarlier O s) hg hs.2
    simpa [OrderedBranchTarget.grow, orderedBranchWidth, Nat.add_assoc] using h

/-- The distinguished edge has `2*a-1` edges, with the proximal tip the
original root. Every other edge is added by `attach` with `2*width` edges. -/
def orderedBranchCentral (a : ℕ) (ha : 0 < a) : OrderedBranchTarget where
  V := Fin (2*a)
  graph := SimpleGraph.pathGraph (2*a)
  root := pathFirst (by omega)
  tip := fun i => match i with
    | 0 => pathLast (by omega)
    | _+1 => pathFirst (by omega)

def orderedBranchRightEarlier (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | _+1 => [a]

/-- The exact target graph of a two-sided rooted ordered edge subdivision. -/
def orderedBranchTree (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep) : OrderedBranchTarget :=
  (((orderedBranchCentral a ha).grow right).reset).grow left

/-- Direct finite balanced alpha construction. There is no labeling provider,
no asymptotic premise, and no port-equation input. -/
theorem orderedBranchTree_indexing (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep)
    (hr : OrderedBranchAdmissible (orderedBranchRightEarlier a) right)
    (hl : OrderedBranchAdmissible (fun _ => []) left) :
    Nonempty (AlphaIndexing (orderedBranchTree a ha right left).graph
      (a+orderedBranchWidth right+orderedBranchWidth left)
      (a+orderedBranchWidth right+orderedBranchWidth left)) := by
  have ht : AllowedPathEndpoint (2*a) 0 := by constructor <;> omega
  have hp := exists_path_ports (2*a) 0 ht
  have hsize : (2*a+1)/2=a := by omega
  have hsize' : (2*a)/2=a := by omega
  rw [hsize, hsize'] at hp
  obtain ⟨f, hin, hroot, hout⟩ := hp
  have hO : ∀ i, classDeficit (f.vertex ((orderedBranchCentral a ha).tip i)) ≤
      (orderedBranchRightEarlier a i).sum := by
    intro i
    cases i with
    | zero => simpa [orderedBranchCentral, orderedBranchRightEarlier] using hout.le
    | succ i =>
      change classDeficit (f.vertex (pathFirst _)) ≤ [a].sum
      rw [hroot]
      simp
  obtain ⟨g, hg⟩ := orderedBranch_grow_right (orderedBranchCentral a ha) a f
    (orderedBranchRightEarlier a) hO right hr
  apply orderedBranch_grow_left (((orderedBranchCentral a ha).grow right).reset) _ g (fun _ => []) _ left hl
  intro i
  change classIndex (g.vertex ((orderedBranchCentral a ha).grow right).root) ≤ 0
  rw [hg]
  exact hin.le

/-- Ordinary alpha labels on the actual target, with the exact balanced cut. -/
theorem orderedBranchTree_balanced_alpha (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep)
    (hr : OrderedBranchAdmissible (orderedBranchRightEarlier a) right)
    (hl : OrderedBranchAdmissible (fun _ => []) left) :
    ∃ F : AlphaLabeling (orderedBranchTree a ha right left).graph
      (2*(a+orderedBranchWidth right+orderedBranchWidth left)-1),
      F.cut = a+orderedBranchWidth right+orderedBranchWidth left := by
  obtain ⟨f⟩ := orderedBranchTree_indexing a ha right left hr hl
  have he : 2*(a+orderedBranchWidth right+orderedBranchWidth left)-1 =
      (a+orderedBranchWidth right+orderedBranchWidth left)+
      (a+orderedBranchWidth right+orderedBranchWidth left)-1 := by omega
  rw [he]
  exact ⟨f.toAlphaLabeling, rfl⟩

end ExactPath
