import ExactPath.OrderedSchedulingIndexedTarget

/-! # Operational unit-cost machine for the refined scheduling algorithm

Inputs are indexed adjacency and length arrays. Every dynamic primitive below
emits an instruction into a trace; cost is trace length, never a reserved field.
Array operations, Boolean operations, and elementary natural/rational arithmetic
are unit instructions. An allocation yields a placeholder block; tabulate writes
all indices before any client reads it. Loop/list construction instructions are
also charged. These semantics make no bit-complexity or Lean-runtime claim.
-/
namespace ExactPath.OrderedPattern.Scheduling.Operational

inductive Op where
  | alloc | read | write | loop | branch | cons
  | boolAnd | boolOr | boolNot | natEq | natLe | natLt | natAdd | natDiv | natMod
  | ratAdd | ratSub | ratMul | ratDiv | ratLe
  deriving DecidableEq, Repr

structure Run (α : Type) where
  value : α
  trace : List Op

namespace Run

def cost {α : Type} (x : Run α) : ℕ := x.trace.length

def pure {α : Type} (x : α) : Run α := ⟨x,[]⟩
def bind {α β : Type} (x : Run α) (f : α → Run β) : Run β :=
  let y := f x.value
  ⟨y.value,x.trace ++ y.trace⟩

instance : Monad Run where
  pure := pure
  bind := bind

@[simp] theorem value_pure {α : Type} (x : α) : (Pure.pure x : Run α).value = x := rfl
@[simp] theorem cost_pure {α : Type} (x : α) : (Pure.pure x : Run α).cost = 0 := rfl
@[simp] theorem value_bind {α β : Type} (x : Run α) (f : α → Run β) :
    (x >>= f).value = (f x.value).value := rfl
@[simp] theorem cost_bind {α β : Type} (x : Run α) (f : α → Run β) :
    (x >>= f).cost = x.cost + (f x.value).cost := by
  change (x.trace ++ (f x.value).trace).length = _
  simp [cost]

end Run

def emit {α : Type} (op : Op) (x : α) : Run α := ⟨x,[op]⟩
@[simp] theorem emit_value {α : Type} (op : Op) (x : α) : (emit op x).value=x := rfl
@[simp] theorem emit_cost {α : Type} (op : Op) (x : α) : (emit op x).cost=1 := rfl

def read {α : Type} {n : ℕ} (a : Vector α n) (i : Fin n) : Run α := emit .read a[i]
def write {α : Type} {n : ℕ} (a : Vector α n) (i : Fin n) (x : α) : Run (Vector α n) :=
  emit .write (a.set i.val x)
def allocate {α : Type} (n : ℕ) (placeholder : α) : Run (Vector α n) :=
  emit .alloc (Vector.replicate n placeholder)
def andB (a b : Bool) : Run Bool := emit .boolAnd (a && b)
def orB (a b : Bool) : Run Bool := emit .boolOr (a || b)
def notB (a : Bool) : Run Bool := emit .boolNot (!a)
def eqN (a b : ℕ) : Run Bool := emit .natEq (decide (a=b))
def leN (a b : ℕ) : Run Bool := emit .natLe (decide (a≤b))
def ltN (a b : ℕ) : Run Bool := emit .natLt (decide (a<b))
def addN (a b : ℕ) : Run ℕ := emit .natAdd (a+b)
def divN (a b : ℕ) : Run ℕ := emit .natDiv (a/b)
def modN (a b : ℕ) : Run ℕ := emit .natMod (a%b)
def addQ (a b : ℚ) : Run ℚ := emit .ratAdd (a+b)
def subQ (a b : ℚ) : Run ℚ := emit .ratSub (a-b)
def mulQ (a b : ℚ) : Run ℚ := emit .ratMul (a*b)
def divQ (a b : ℚ) : Run ℚ := emit .ratDiv (a/b)
def leQ (a b : ℚ) : Run Bool := emit .ratLe (decide (a≤b))

/-- Conditional execution itself is priced; the unselected computation is not run. -/
def choose {α : Type} (b : Bool) (yes no : Unit → Run α) : Run α := do
  let _ ← emit .branch ()
  if b then yes () else no ()

@[simp] theorem choose_value {α : Type} (b : Bool) (yes no : Unit → Run α) :
    (choose b yes no).value = if b then (yes ()).value else (no ()).value := by
  cases b <;> simp [choose]
@[simp] theorem choose_cost {α : Type} (b : Bool) (yes no : Unit → Run α) :
    (choose b yes no).cost = 1 + if b then (yes ()).cost else (no ()).cost := by
  cases b <;> simp [choose]

/-- All callbacks return traced computations, never unpriced effects. -/
def mapList {α β : Type} (f : α → Run β) : List α → Run (List β)
  | [] => emit .loop []
  | a::as => do
    let _ ← emit .loop ()
    let b ← f a
    let bs ← mapList f as
    emit .cons (b::bs)

 theorem mapList_value {α β : Type} (f : α → Run β) (l : List α) :
    (mapList f l).value = l.map (fun a => (f a).value) := by
  induction l <;> simp_all [mapList,Run.bind,Run.pure]

 theorem mapList_cost {α β : Type} (f : α → Run β) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (f a).cost ≤ B) : (mapList f l).cost ≤ (B+2)*l.length+1 := by
  induction l with
  | nil => simp [mapList]
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [mapList,Run.cost_bind,emit_cost,emit_value,List.length_cons]
    nlinarith

/-- Construct the vertex indices explicitly; no Fintype enumeration is input. -/
def indices : (n : ℕ) → Run (List (Fin n))
  | 0 => emit .loop []
  | n+1 => do
    let _ ← emit .loop ()
    let old ← indices n
    let lifted ← mapList (fun i : Fin n => emit .natAdd i.succ) old
    emit .cons (0::lifted)

 theorem indices_value (n : ℕ) : (indices n).value = List.finRange n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [indices,Run.bind,Run.pure,mapList_value,ih,List.finRange_succ]

 theorem indices_cost (n : ℕ) : (indices n).cost ≤ 3*(n+1)^2 := by
  induction n with
  | zero => simp [indices]
  | succ n ih =>
    have hm := mapList_cost (fun i : Fin n => emit .natAdd i.succ) (indices n).value 1
      (fun _ _ => by simp)
    rw [indices_value,List.length_finRange] at hm
    simp only [indices,Run.cost_bind,emit_cost,emit_value,indices_value]
    nlinarith

/-- Fill a fresh array by an explicit priced traversal. Callbacks do not read
the output array; placeholder contents cannot affect the completed result. -/
def tabulate {α : Type} {n : ℕ} (placeholder : α) (f : Fin n → Run α) :
    List (Fin n) → Run (Vector α n)
  | [] => do
    let _ ← emit .loop ()
    allocate n placeholder
  | i::is => do
    let _ ← emit .loop ()
    let tail ← tabulate placeholder f is
    let x ← f i
    write tail i x

 theorem tabulate_cost {α : Type} {n : ℕ} (placeholder : α) (f : Fin n → Run α)
    (l : List (Fin n)) (B : ℕ) (h : ∀ i ∈ l, (f i).cost ≤ B) :
    (tabulate placeholder f l).cost ≤ (B+2)*l.length+2 := by
  induction l with
  | nil => simp only [tabulate,Run.cost_bind,emit_cost,allocate,List.length_nil,Nat.mul_zero]; norm_num
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [tabulate,Run.cost_bind,emit_cost,emit_value,write,List.length_cons]
    nlinarith

 theorem tabulate_get {α : Type} {n : ℕ} (placeholder : α) (f : Fin n → Run α)
    (l : List (Fin n)) (i : Fin n) (hi : i∈l) :
    (tabulate placeholder f l).value[i] = (f i).value := by
  induction l with
  | nil => simp at hi
  | cons j js ih =>
    simp only [tabulate,Run.value_bind,emit_value,write]
    by_cases h : i=j
    · subst j; simp
    · have hmem : i∈js := (List.mem_cons.mp hi).resolve_left h
      have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
      simpa [hn,Ne.symm hn] using ih hmem

end ExactPath.OrderedPattern.Scheduling.Operational
