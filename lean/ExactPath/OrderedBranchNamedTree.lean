import ExactPath.OrderedBranchPackets
import ExactPath.OrderedBranchConventional

namespace ExactPath

namespace OrderedBranchPacketData

def single (n : ℕ) (hn : 0<n) : OrderedBranchPacketData where
  E := Fin 1
  length := fun _ => n
  positive := fun _ => hn
  parent := fun _ => none
  parent_ne := by intro; simp

def singleVertexEquiv (n : ℕ) (hn : 0<n) : Fin (n+1) ≃ (single n hn).Vertex where
  toFun := Fin.cases none (fun i => some ⟨(0 : Fin 1), i⟩)
  invFun := fun x => match x with | none => 0 | some ⟨_,i⟩ => i.succ
  left_inv := by intro i; induction i using Fin.cases <;> rfl
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some x =>
      rcases x with ⟨e,i⟩
      have he : e=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance e 0
      subst e
      rfl

@[simp] theorem singleVertexEquiv_zero (n : ℕ) (hn : 0<n) :
    singleVertexEquiv n hn 0 = none := rfl

@[simp] theorem singleVertexEquiv_succ (n : ℕ) (hn : 0<n) (i : Fin n) :
    singleVertexEquiv n hn i.succ = some ⟨(0 : Fin 1),i⟩ := rfl

def singleIso (n : ℕ) (hn : 0<n) :
    SimpleGraph.pathGraph (n+1) ≃g (single n hn).graph where
  toEquiv := singleVertexEquiv n hn
  map_rel_iff' := by
    intro x y
    change (single n hn).graph.Adj (singleVertexEquiv n hn x) (singleVertexEquiv n hn y) ↔ _
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases <;>
        simp only [singleVertexEquiv_zero, singleVertexEquiv_succ] <;>
        simp [graph, single, SimpleGraph.pathGraph_adj]
    | succ x =>
      induction y using Fin.cases <;>
        simp only [singleVertexEquiv_zero, singleVertexEquiv_succ] <;>
        simp [graph, single, SimpleGraph.pathGraph_adj]

end OrderedBranchPacketData

/-- Named edge data and the current distal-port names; no labels occur. -/
structure OrderedBranchNamedState where
  data : OrderedBranchPacketData
  port : ℕ → Option data.E

def OrderedBranchNamedState.target (S : OrderedBranchNamedState) : OrderedBranchTarget where
  V := S.data.Vertex
  graph := S.data.graph
  root := none
  tip i := S.data.tip (S.port i)

def OrderedBranchNamedState.attach (S : OrderedBranchNamedState) (s : OrderedBranchStep) :
    OrderedBranchNamedState where
  data := S.data.attach (S.port s.parent) (2*s.width) (by have := s.positive; omega)
  port i := match i with
    | 0 => some (.inr 0)
    | j+1 => (S.port j).map Sum.inl

def OrderedBranchNamedState.attachIso (S : OrderedBranchNamedState) (s : OrderedBranchStep) :
    OrderedBranchIso (S.target.attach s) (S.attach s).target where
  graphIso := S.data.attachIso (S.port s.parent) (2*s.width) (by have := s.positive; omega)
  root_eq := rfl
  tip_eq i := by
    cases i with
    | zero => rfl
    | succ i =>
      change S.data.attachVertex _ _ _ (.inl (S.data.tip (S.port i))) =
        (S.data.attach _ _ _).tip ((S.port i).map Sum.inl)
      cases hp : S.port i <;> rfl

def OrderedBranchNamedState.grow : OrderedBranchNamedState → List OrderedBranchStep → OrderedBranchNamedState
  | S, [] => S
  | S, s::ss => (S.attach s).grow ss

def OrderedBranchNamedState.growIso (S : OrderedBranchNamedState) (ss : List OrderedBranchStep) :
    OrderedBranchIso (S.target.grow ss) (S.grow ss).target := by
  induction ss generalizing S with
  | nil => exact .refl S.target
  | cons s ss ih => exact ((S.attachIso s).grow ss).trans (ih (S.attach s))

def OrderedBranchNamedState.reset (S : OrderedBranchNamedState) : OrderedBranchNamedState :=
  { S with port := fun _ => none }

def orderedBranchNamedCentral (a : ℕ) (ha : 0<a) : OrderedBranchNamedState where
  data := .single (2*a-1) (by omega)
  port i := match i with | 0 => some (0 : Fin 1) | _+1 => none

def orderedBranchPathCastIso (n m : ℕ) (h : n=m) :
    SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph m where
  toEquiv := finCongr h
  map_rel_iff' := by intro x y; simp [SimpleGraph.pathGraph_adj]

def orderedBranchNamedCentralIso (a : ℕ) (ha : 0<a) :
    OrderedBranchIso (orderedBranchCentral a ha) (orderedBranchNamedCentral a ha).target where
  graphIso := (orderedBranchPathCastIso (2*a) ((2*a-1)+1) (by omega)).trans
    (OrderedBranchPacketData.singleIso (2*a-1) (by omega))
  root_eq := by rfl
  tip_eq i := by
    cases i with
    | zero =>
      change OrderedBranchPacketData.singleVertexEquiv _ _
        ((finCongr (show 2*a=(2*a-1)+1 by omega)) (pathLast (show 0<2*a by omega))) = _
      have hh : (finCongr (show 2*a=(2*a-1)+1 by omega)) (pathLast (show 0<2*a by omega)) =
          (pathLast (show 0<2*a-1 by omega)).succ := by
        apply Fin.ext
        simp [pathLast]
        omega
      rw [hh]
      exact OrderedBranchPacketData.singleVertexEquiv_succ _ _ _
    | succ i => rfl

def orderedBranchNamedTree (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep) : OrderedBranchNamedState :=
  (((orderedBranchNamedCentral a ha).grow right).reset).grow left

def orderedBranchNamedTreeIso (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep) :
    OrderedBranchIso (orderedBranchTree a ha right left)
      (orderedBranchNamedTree a ha right left).target := by
  have e := ((orderedBranchNamedCentralIso a ha).grow right).trans
    ((orderedBranchNamedCentral a ha).growIso right)
  exact (e.reset.grow left).trans
    ((((orderedBranchNamedCentral a ha).grow right).reset).growIso left)

/-- Balanced alpha labels on independently defined simultaneous-subdivision
adjacency, with named original child endpoints and no graph-iso premise. -/
theorem orderedBranchNamed_balanced_alpha (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep)
    (hr : (orderedBranchRightHistory a).admissible right)
    (hl : orderedBranchLeftHistory.admissible left) :
    ∃ F : AlphaLabeling (orderedBranchNamedTree a ha right left).data.graph
      (2*(a+orderedBranchWidth right+orderedBranchWidth left)-1),
      F.cut = a+orderedBranchWidth right+orderedBranchWidth left := by
  obtain ⟨F, hF⟩ := orderedBranch_ancestor_balanced_alpha a ha right left hr hl
  exact ⟨F.pullback (orderedBranchNamedTreeIso a ha right left).graphIso.symm, hF⟩

end ExactPath
