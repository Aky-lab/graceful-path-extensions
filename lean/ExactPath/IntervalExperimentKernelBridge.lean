import ExactPath.IntervalExperimentKernel
import ExactPath.IntervalExperimentCertificates

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0
local instance : Ord Edge := lexOrd

theorem insertBy_eq {α : Type} (le : α → α → Bool) (a : α) (xs : List α) :
    insertBy le a xs = xs.orderedInsert (fun a b => le a b=true) a := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [insertBy, List.orderedInsert]; split <;> simp_all

theorem sortBy_eq {α : Type} (le : α → α → Bool) (xs : List α) :
    sortBy le xs=xs.insertionSort (fun a b => le a b=true) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [sortBy, ih, List.insertionSort_cons] using insertBy_eq le x _

@[simp] theorem sortEdges_eq (es : Order) :
    sortBy lexLE es=ExactPath.IntervalExperiment.sortEdges es := by
  rw [sortBy_eq]
  rfl

def Cut.toPublic (c : Cut) : ExactPath.IntervalExperiment.Cut := ⟨c.gap,c.bridge⟩

@[simp] theorem Cut.toPublic_inj (a b : Cut) : a.toPublic=b.toPublic ↔ a=b := by
  cases a; cases b
  simp only [toPublic, ExactPath.IntervalExperiment.Cut.mk.injEq, Cut.mk.injEq]
  rfl

@[simp] theorem normalize_eq (es : Order) :
    normalize es=ExactPath.IntervalExperiment.normalize es := by
  simp only [normalize, ExactPath.IntervalExperiment.normalize, sortBy_eq,
    ExactPath.IntervalExperiment.sortEdges]
  rfl

@[simp] theorem flatLengths_eq (outer : Order) (gap : Nat) :
    flatLengths outer gap=ExactPath.IntervalExperiment.flatLengths outer gap := by
  simp only [flatLengths, ExactPath.IntervalExperiment.flatLengths, sortBy_eq,
    decide_eq_true_eq]
  rfl

@[simp] theorem cutGood_eq (outer : Order) (size gap : Nat) :
    cutGood outer size gap=ExactPath.IntervalExperiment.cutGood outer size gap := by
  simp only [cutGood, ExactPath.IntervalExperiment.cutGood, flatLengths_eq]

@[simp] theorem bridgeCandidates_eq (outer : Order) (size gap j : Nat) :
    bridgeCandidates outer size gap j=
      ExactPath.IntervalExperiment.bridgeCandidates outer size gap j := by
  simp only [bridgeCandidates, ExactPath.IntervalExperiment.bridgeCandidates, flatLengths_eq]
  rfl

@[simp] theorem cuts_eq (outer : Order) (size : Nat) :
    (cuts outer size).map Cut.toPublic=ExactPath.IntervalExperiment.cuts outer size := by
  simp only [cuts, ExactPath.IntervalExperiment.cuts, List.map_flatMap,
    cutGood_eq, bridgeCandidates_eq]
  apply List.flatMap_congr
  intro gap _
  split <;> simp [List.map_flatMap, List.map_map, Function.comp_def, Cut.toPublic] <;> rfl

@[simp] theorem join_eq (outer inside : Order) (size : Nat) (cut : Cut) (flip : Bool) :
    join outer inside size cut flip=
      ExactPath.IntervalExperiment.join outer inside size cut.toPublic flip := by
  unfold join ExactPath.IntervalExperiment.join
  rw [normalize_eq]
  rfl

@[simp] theorem orderCode_eq (es : Order) : orderCode es=ExactPath.IntervalExperiment.orderCode es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [orderCode, ExactPath.IntervalExperiment.orderCode, ih]

@[simp] theorem decodeOrder_eq (n code : Nat) :
    decodeOrder n code=ExactPath.IntervalExperiment.decodeOrder n code := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    simp only [decodeOrder, ExactPath.IntervalExperiment.decodeOrder, ih]
    rfl

def KeyTree.toPublic : KeyTree → ExactPath.IntervalExperiment.KeyTree
  | .nil => .nil
  | .node l k r => .node l.toPublic k r.toPublic

@[simp] theorem KeyTree.public_size (t : KeyTree) : t.toPublic.size=t.size := by
  induction t with
  | nil => rfl
  | node l k r ihl ihr => simp only [toPublic, size, ExactPath.IntervalExperiment.KeyTree.size, ihl, ihr]

@[simp] theorem KeyTree.public_contains (t : KeyTree) (k : Nat) :
    t.toPublic.contains k=t.contains k := by
  induction t with
  | nil => rfl
  | node l v r ihl ihr => simp only [toPublic, contains, ExactPath.IntervalExperiment.KeyTree.contains, ihl, ihr]

@[simp] theorem KeyTree.public_all (t : KeyTree) (p : Nat → Bool) : t.toPublic.all p=t.all p := by
  induction t with
  | nil => rfl
  | node l k r ihl ihr => simp only [toPublic, all, ExactPath.IntervalExperiment.KeyTree.all, ihl, ihr]

@[simp] theorem KeyTree.public_check (t : KeyTree) (lo hi : Nat) : t.toPublic.check lo hi=t.check lo hi := by
  induction t generalizing lo hi with
  | nil => rfl
  | node l k r ihl ihr => simp only [toPublic, check, ExactPath.IntervalExperiment.KeyTree.check, ihl, ihr]

def JoinWitness.toPublic (w : JoinWitness) : ExactPath.IntervalExperiment.JoinWitness :=
  ⟨w.size,w.outerCode,w.innerCode,w.cut.toPublic,w.flipped⟩

@[simp] theorem witnessOrder_eq (n : Nat) (w : JoinWitness) :
    witnessOrder n w=ExactPath.IntervalExperiment.witnessOrder n w.toPublic := by
  simp only [witnessOrder, ExactPath.IntervalExperiment.witnessOrder, JoinWitness.toPublic,
    join_eq, decodeOrder_eq]

@[simp] theorem witnessCheck_eq (C : Nat → KeyTree) (n key : Nat) (w : JoinWitness) :
    witnessCheck C n key w=
      ExactPath.IntervalExperiment.witnessCheck (fun n => (C n).toPublic) n key w.toPublic := by
  simp only [witnessCheck, ExactPath.IntervalExperiment.witnessCheck, JoinWitness.toPublic,
    KeyTree.public_contains, orderCode_eq, witnessOrder_eq, decodeOrder_eq]
  rw [← cuts_eq]
  simp only [List.any_map, Function.comp_def, Cut.toPublic_inj]
  rfl

/-- Converts the compact data without assuming any correctness of its contents. -/
def WitnessTree.toPublic : WitnessTree → ExactPath.IntervalExperiment.WitnessTree
  | .nil => .nil
  | .node l k w r => .node l.toPublic k w.toPublic r.toPublic

@[simp] theorem WitnessTree.public_forget (t : WitnessTree) :
    t.toPublic.forget=t.forget.toPublic := by
  induction t with
  | nil => rfl
  | node l k w r ihl ihr =>
    simp only [toPublic, forget, KeyTree.toPublic, ExactPath.IntervalExperiment.WitnessTree.forget, ihl, ihr]

@[simp] theorem WitnessTree.public_checkAll (t : WitnessTree) (C : Nat → KeyTree) (n : Nat) :
    t.toPublic.checkAll (fun n => (C n).toPublic) n=t.checkAll C n := by
  induction t with
  | nil => rfl
  | node l k w r ihl ihr =>
    simp only [toPublic, checkAll, ExactPath.IntervalExperiment.WitnessTree.checkAll,
      ihl, ihr, witnessCheck_eq]

@[simp] theorem closureAt_eq (C : Nat → KeyTree) (n size outer : Nat) :
    closureAt C n size outer=
      ExactPath.IntervalExperiment.closureAt (fun n => (C n).toPublic) n size outer := by
  simp only [closureAt, ExactPath.IntervalExperiment.closureAt, decodeOrder_eq]
  rw [← cuts_eq]
  simp only [List.all_map, KeyTree.public_all, KeyTree.public_contains,
    join_eq, orderCode_eq, Function.comp_def]

@[simp] theorem closureCheck_eq (C : Nat → KeyTree) (n : Nat) :
    closureCheck C n=ExactPath.IntervalExperiment.closureCheck (fun n => (C n).toPublic) n := by
  simp only [closureCheck, ExactPath.IntervalExperiment.closureCheck, KeyTree.public_all]
  congr 1
  funext size
  congr 1
  funext outer
  exact closureAt_eq C n size outer

#print axioms closureCheck_eq
#print axioms WitnessTree.public_checkAll
end ExactPath.IntervalExperiment.Kernel
