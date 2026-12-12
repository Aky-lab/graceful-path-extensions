import ExactPath.DeadlineScheduling
import Mathlib.Data.Rat.Cast.Order

/-! # Executable exact rational deadline tests
The input is a finite decidable partial order, processing times and deadlines.
No total orders are enumerated. All arithmetic in the evaluator is rational.
No claim about bit complexity, runtime, or hardware execution is made.
-/
namespace ExactPath.OrderedPattern.Scheduling.Executable
open Finset DeadlineScheduling
variable {α : Type} [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLE α]
local instance : DecidableLT α := decidableLTOfDecidableLE

def deadlines (D : α → ℚ) (v : α) : Finset ℚ :=
  (univ.filter (fun w => v ≤ w)).image D

theorem deadlines_nonempty (D : α → ℚ) (v : α) : (deadlines D v).Nonempty :=
  ⟨D v, mem_image.mpr ⟨v, by simp, rfl⟩⟩

def effectiveQ (D : α → ℚ) (v : α) : ℚ :=
  (deadlines D v).min' (deadlines_nonempty D v)

theorem effectiveQ_le (D : α → ℚ) {v w : α} (h : v ≤ w) : effectiveQ D v ≤ D w := by
  exact min'_le _ _ (mem_image.mpr ⟨w, by simpa [deadlines] using h, rfl⟩)

theorem effectiveQ_witness (D : α → ℚ) (v : α) :
    ∃ w, v ≤ w ∧ effectiveQ D v = D w := by
  obtain ⟨w, hw, he⟩ := mem_image.mp (min'_mem (deadlines D v) (deadlines_nonempty D v))
  exact ⟨w, (mem_filter.mp hw).2, he.symm⟩

/-- Exactly one finite threshold test per job. -/
def check (p D : α → ℚ) : Bool :=
  decide (∀ v, (∑ w ∈ univ.filter (fun w => effectiveQ D w ≤ effectiveQ D v), p w) ≤ effectiveQ D v)

theorem effective_cast (D : α → ℚ) (v : α) :
    (effectiveQ D v : ℝ) = effective (fun w => (D w : ℝ)) v := by
  apply le_antisymm
  · obtain ⟨w, hw, he⟩ := effective_witness (fun w => (D w : ℝ)) v
    rw [he]
    exact_mod_cast effectiveQ_le D hw
  · obtain ⟨w, hw, he⟩ := effectiveQ_witness D v
    rw [he]
    exact effective_le _ hw

/-- The executable Boolean is exactly the real scheduling criterion. -/
theorem check_iff (p D : α → ℚ) :
    check p D = true ↔ DeadlineTest (fun w => (p w : ℝ)) (fun w => (D w : ℝ)) := by
  classical
  simp only [check, decide_eq_true_eq, DeadlineTest, demand, ← effective_cast]
  have hf (v : α) :
      (univ.filter fun w => (effectiveQ D w : ℝ) ≤ (effectiveQ D v : ℝ)) =
      (univ.filter fun w => effectiveQ D w ≤ effectiveQ D v) := by
    ext w
    simp
  simp only [hf]
  constructor
  · intro h v
    exact_mod_cast h v
  · intro h v
    exact_mod_cast h v

/-- Sound and complete, with the witness schedule constructed by the existing
earliest-effective-deadline theorem. -/
theorem check_iff_schedule (p D : α → ℚ) (hp : ∀ v, 0 < p v) :
    check p D = true ↔
      ∃ s : Schedule α, Feasible s (fun w => (p w : ℝ)) (fun w => (D w : ℝ)) := by
  rw [check_iff, feasible_iff_deadlineTest]
  intro v
  exact_mod_cast hp v

/-- Ancestor work computed with exact rational arithmetic. -/
def ancestorQ (p : α → ℚ) (v : α) : ℚ :=
  ∑ w ∈ univ.filter (fun w => w < v), p w

def marginCheck (p : α → ℚ) (eta : ℚ) : Bool :=
  check p (fun v => ancestorQ p v + (1 + 1 / (1 + eta)) * p v)

def packetCheck (a : α → ℕ) : Bool :=
  check (fun v => (a v : ℚ))
    (fun v => ancestorQ (fun w => (a w : ℚ)) v + 2 * (a v : ℚ) - 1)

 theorem ancestor_cast (p : α → ℚ) (v : α) :
    (ancestorQ p v : ℝ) = ancestorWork (fun w => (p w : ℝ)) v := by
  classical
  simp only [ancestorQ, ancestorWork, Rat.cast_sum]
  apply Finset.sum_congr
  · ext w; simp
  · intros; rfl

 theorem marginCheck_iff (p : α → ℚ) (eta : ℚ) :
    marginCheck p eta = true ↔
      DeadlineTest (fun w => (p w : ℝ))
        (fun v => ancestorWork (fun w => (p w : ℝ)) v +
          (1 + 1 / (1 + (eta : ℝ))) * (p v : ℝ)) := by
  rw [marginCheck, check_iff]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, ancestor_cast]

 theorem packetCheck_iff (a : α → ℕ) :
    packetCheck a = true ↔ DeadlineTest (fun w => (a w : ℝ))
      (fun v => ancestorWork (fun w => (a w : ℝ)) v + 2 * (a v : ℝ) - 1) := by
  rw [packetCheck, check_iff]
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
    Rat.cast_one, ancestor_cast]

/-- An executable smoke test, checked by kernel reduction (not native_decide). -/
example : check (α := Fin 2) (fun _ => 1) (fun _ => 2) = true := by decide +kernel
example : check (α := Fin 2) (fun _ => 1) (fun _ => 1) = false := by decide +kernel

end ExactPath.OrderedPattern.Scheduling.Executable
