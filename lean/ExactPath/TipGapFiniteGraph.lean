import ExactPath.TipGapInsertionExact
import ExactPath.ConnectorGraph
import ExactPath.RootedTreeInduction
import Mathlib.Data.List.NodupEquivFin

/-! Generic, literal finite graphs for the remaining tip-gap certificates.
A code gives the earlier parent of each positive-numbered vertex. -/
namespace ExactPath.TipGap.Finite
open RegularGap

abbrev ParentCode (n : ℕ) := Fin n → Fin (n+1)

def GoodParent {n : ℕ} (p : ParentCode n) : Prop := ∀ i, (p i).val < i.val+1
instance {n : ℕ} (p : ParentCode n) : Decidable (GoodParent p) :=
  inferInstanceAs (Decidable (∀ i, (p i).val < i.val+1))

def codeEdge {n : ℕ} (p : ParentCode n) (i : Fin n) : Sym2 (Fin (n+1)) := s(p i,i.succ)
def codeGraph {n : ℕ} (p : ParentCode n) : SimpleGraph (Fin (n+1)) :=
  SimpleGraph.fromEdgeSet (Set.range (codeEdge p))
instance {n : ℕ} (p : ParentCode n) : DecidableRel (codeGraph p).Adj := fun x y =>
  inferInstanceAs (Decidable ((∃ i, codeEdge p i = s(x,y)) ∧ x ≠ y))

theorem parent_ne_child {n : ℕ} {p : ParentCode n} (hp : GoodParent p) (i : Fin n) :
    p i ≠ i.succ := by
  intro h
  have := hp i
  have := congrArg Fin.val h
  simp only [Fin.val_succ] at this
  omega

theorem codeEdge_mem {n : ℕ} {p : ParentCode n} (hp : GoodParent p) (i : Fin n) :
    codeEdge p i ∈ (codeGraph p).edgeSet := by
  rw [codeGraph,SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨i,rfl⟩,by simpa [codeEdge] using parent_ne_child hp i⟩

theorem codeEdge_injective {n : ℕ} {p : ParentCode n} (hp : GoodParent p) :
    Function.Injective (codeEdge p) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Fin.succ_injective _ h.2
  · have hi := hp i
    have hj := hp j
    have h1 := congrArg Fin.val h.1
    have h2 := congrArg Fin.val h.2
    simp only [Fin.val_succ] at h1 h2
    omega

noncomputable def codeEdgeEquiv {n : ℕ} {p : ParentCode n} (hp : GoodParent p) :
    Fin n ≃ (codeGraph p).edgeSet :=
  Equiv.ofBijective (fun i => ⟨codeEdge p i,codeEdge_mem hp i⟩) ⟨
    fun _ _ h => codeEdge_injective hp (congrArg Subtype.val h), by
    rintro ⟨e,he⟩
    rw [codeGraph,SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨i,hi⟩ := he.1
    exact ⟨i,Subtype.ext hi⟩⟩

theorem codeGraph_card_edges {n : ℕ} {p : ParentCode n} (hp : GoodParent p) :
    Nat.card (codeGraph p).edgeSet = n := by
  rw [← Nat.card_congr (codeEdgeEquiv hp)]
  simp

theorem codeGraph_connected {n : ℕ} {p : ParentCode n} (hp : GoodParent p) :
    (codeGraph p).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0,?_⟩
  intro v
  have aux : ∀ k, ∀ v : Fin (n+1), v.val=k → (codeGraph p).Reachable 0 v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hz : v.val=0
      · have he : v=0 := Fin.ext hz
        rw [he]
      · let i : Fin n := ⟨v.val-1,by have := v.isLt; omega⟩
        have hi : i.succ=v := Fin.ext (by dsimp [i]; omega)
        have hadj : (codeGraph p).Adj (p i) i.succ := codeEdge_mem hp i
        have hlt : (p i).val < k := (hp i).trans_eq (by dsimp [i]; omega)
        exact (ih _ hlt (p i) rfl).trans (hi ▸ hadj.reachable)
  exact aux v.val v rfl

theorem codeGraph_isTree {n : ℕ} {p : ParentCode n} (hp : GoodParent p) :
    (codeGraph p).IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  refine ⟨codeGraph_connected hp,?_⟩
  rw [codeGraph_card_edges hp]
  simp

def codeLengths {n : ℕ} (p : ParentCode n) (f : Fin (n+1) → ℕ) : List ℕ :=
  List.ofFn (fun i => Nat.dist (f (p i)) (f i.succ))

theorem codeLengths_graceful {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (f : GracefulLabeling (codeGraph p) n) :
    (codeLengths p (fun v => (f.label v).val)).Nodup :=
  graceful_inventory f (codeEdgeEquiv hp) (codeEdgeEquiv hp).injective

theorem codeLengths_iff_graceful {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (f : Fin (n+1) ≃ Fin (n+1)) :
    (codeLengths p (fun v => (f v).val)).Nodup ↔ IsGracefulOrder (codeGraph p) f := by
  constructor
  · intro hn
    apply (isGracefulOrder_iff_length_injective f (codeGraph_card_edges hp)).mpr
    rw [codeLengths,List.nodup_ofFn] at hn
    intro e e' he
    obtain ⟨i,rfl⟩ := (codeEdgeEquiv hp).surjective e
    obtain ⟨j,rfl⟩ := (codeEdgeEquiv hp).surjective e'
    exact congrArg (codeEdgeEquiv hp) (hn he)
  · rintro ⟨F,hF⟩
    simpa only [hF] using codeLengths_graceful hp F

/-- Add the new highest-numbered vertex, at an arbitrary old vertex. -/
def appendParent {n : ℕ} (p : ParentCode n) (a : Fin (n+1)) : ParentCode (n+1) :=
  Fin.lastCases a.castSucc (fun i => (p i).castSucc)

@[simp] theorem appendParent_old {n : ℕ} (p : ParentCode n) (a : Fin (n+1)) (i : Fin n) :
    appendParent p a i.castSucc = (p i).castSucc := by simp [appendParent]
@[simp] theorem appendParent_new {n : ℕ} (p : ParentCode n) (a : Fin (n+1)) :
    appendParent p a (Fin.last n) = a.castSucc := by simp [appendParent]

theorem good_appendParent {n : ℕ} {p : ParentCode n} (hp : GoodParent p) (a : Fin (n+1)) :
    GoodParent (appendParent p a) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using a.isLt
  · simpa using hp j

end ExactPath.TipGap.Finite
