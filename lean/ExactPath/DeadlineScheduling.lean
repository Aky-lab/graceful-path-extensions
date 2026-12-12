import Mathlib.Tactic
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic

/-!
# Effective deadlines for finite precedence schedules

Jobs form an arbitrary finite partial order (in particular, rooted edge jobs
ordered by ancestry). A schedule is an actual linear order extending that
partial order. Its completion times are prefix sums, so there is no idle time.
The proof constructs an earliest-effective-deadline order, breaking ties by a
linear extension of the precedence order. No schedule is assumed as an oracle.
This is an existence theorem, not a computational complexity claim.
-/
namespace ExactPath.DeadlineScheduling
open Finset
attribute [local instance] Classical.propDecidable
variable {α : Type*} [Fintype α] [PartialOrder α]

noncomputable def descendantDeadlines (D : α → ℝ) (v : α) : Finset ℝ := by
  classical
  exact (univ.filter fun w => v ≤ w).image D

 theorem descendantDeadlines_nonempty (D : α → ℝ) (v : α) :
    (descendantDeadlines D v).Nonempty := by
  classical
  exact ⟨D v, mem_image.mpr ⟨v, by simp, rfl⟩⟩

noncomputable def effective (D : α → ℝ) (v : α) : ℝ :=
  (descendantDeadlines D v).min' (descendantDeadlines_nonempty D v)

 theorem effective_le (D : α → ℝ) {v w : α} (h : v ≤ w) : effective D v ≤ D w := by
  classical
  exact min'_le _ _ (mem_image.mpr ⟨w, by simpa [descendantDeadlines] using h, rfl⟩)

 theorem effective_witness (D : α → ℝ) (v : α) :
    ∃ w, v ≤ w ∧ effective D v = D w := by
  classical
  have h := min'_mem (descendantDeadlines D v) (descendantDeadlines_nonempty D v)
  obtain ⟨w, hw, he⟩ := mem_image.mp h
  exact ⟨w, (mem_filter.mp hw).2, he.symm⟩

 theorem effective_mono (D : α → ℝ) : Monotone (effective D) := by
  intro u v huv
  obtain ⟨w, hvw, hw⟩ := effective_witness D v
  rw [hw]
  exact effective_le D (huv.trans hvw)

structure Schedule (α : Type*) [PartialOrder α] where
  order : LinearOrder α
  respects : ∀ u v : α, u ≤ v → order.le u v

noncomputable def completion (s : Schedule α) (p : α → ℝ) (v : α) : ℝ := by
  classical
  exact ∑ w ∈ univ.filter (fun w => s.order.le w v), p w

 theorem completion_mono (s : Schedule α) (p : α → ℝ) (hp : ∀ v, 0 ≤ p v)
    {u v : α} (h : s.order.le u v) : completion s p u ≤ completion s p v := by
  classical
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, s.order.le_trans w u v (mem_filter.mp hw).2 h⟩
  · intro w _ _; exact hp w

 def Feasible (s : Schedule α) (p D : α → ℝ) : Prop :=
  ∀ v, completion s p v ≤ D v

 theorem feasible_effective (s : Schedule α) (p D : α → ℝ)
    (hp : ∀ v, 0 ≤ p v) (h : Feasible s p D) :
    ∀ v, completion s p v ≤ effective D v := by
  intro v
  obtain ⟨w, hvw, hw⟩ := effective_witness D v
  rw [hw]
  exact (completion_mono s p hp (s.respects v w hvw)).trans (h w)

noncomputable def demand (p d : α → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ v ∈ univ.filter (fun v => d v ≤ t), p v

/-- Only thresholds that actually occur as effective deadlines are tested. -/
def DeadlineTest (p D : α → ℝ) : Prop :=
  ∀ v, demand p (effective D) (effective D v) ≤ effective D v

 theorem test_necessary (s : Schedule α) (p D : α → ℝ)
    (hp : ∀ v, 0 ≤ p v) (h : Feasible s p D) : DeadlineTest p D := by
  classical
  intro v
  let jobs : Finset α := univ.filter fun w => effective D w ≤ effective D v
  have hn : jobs.Nonempty := ⟨v, by simp [jobs]⟩
  letI : LinearOrder α := s.order
  let last := jobs.max' hn
  have hl : last ∈ jobs := max'_mem jobs hn
  have hb : demand p (effective D) (effective D v) ≤ completion s p last := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, le_max' jobs w hw⟩
    · intro w _ _; exact hp w
  exact hb.trans ((feasible_effective s p D hp h last).trans (mem_filter.mp hl).2)

noncomputable def priority (D : α → ℝ) (v : α) : ℝ ×ₗ LinearExtension α :=
  toLex (effective D v, toLinearExtension v)

 theorem priority_injective (D : α → ℝ) : Function.Injective (priority D) := by
  intro u v h
  have := congrArg (fun x : ℝ ×ₗ LinearExtension α => (ofLex x).2) h
  exact this

noncomputable def earliestDeadline (D : α → ℝ) : Schedule α where
  order := LinearOrder.lift' (priority D) (priority_injective D)
  respects u v huv := by
    change priority D u ≤ priority D v
    apply Prod.Lex.toLex_le_toLex.mpr
    rcases lt_or_eq_of_le (effective_mono D huv) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (toLinearExtension (α := α)).monotone huv⟩

 theorem earliestDeadline_monotone (D : α → ℝ) {u v : α}
    (h : (earliestDeadline D).order.le u v) : effective D u ≤ effective D v := by
  change priority D u ≤ priority D v at h
  rcases Prod.Lex.toLex_le_toLex.mp h with h | h
  · exact h.le
  · exact h.1.le

 theorem test_sufficient (p D : α → ℝ) (hp : ∀ v, 0 ≤ p v)
    (h : DeadlineTest p D) : Feasible (earliestDeadline D) p D := by
  classical
  intro v
  have hb : completion (earliestDeadline D) p v ≤ demand p (effective D) (effective D v) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, earliestDeadline_monotone D (mem_filter.mp hw).2⟩
    · intro w _ _; exact hp w
  exact (hb.trans (h v)).trans (effective_le D le_rfl)

/-- The target-only scheduling criterion, for positive real processing times.
It also holds for nonnegative times, as the component lemmas show. -/
theorem feasible_iff_deadlineTest (p D : α → ℝ) (hp : ∀ v, 0 < p v) :
    (∃ s : Schedule α, Feasible s p D) ↔ DeadlineTest p D := by
  constructor
  · rintro ⟨s, hs⟩
    exact test_necessary s p D (fun v => (hp v).le) hs
  · intro h
    exact ⟨earliestDeadline D, test_sufficient p D (fun v => (hp v).le) h⟩

/-- Processing time of the strict ancestors of a job. -/
noncomputable def ancestorWork (p : α → ℝ) (v : α) : ℝ := by
  classical
  exact ∑ w ∈ univ.filter (fun w => w < v), p w

/-- Earlier jobs which are not ancestors, excluding the job itself. -/
noncomputable def interference (s : Schedule α) (p : α → ℝ) (v : α) : ℝ := by
  classical
  exact ∑ w ∈ univ.filter (fun w => s.order.le w v ∧ ¬ w ≤ v), p w

 theorem completion_decomposition (s : Schedule α) (p : α → ℝ) (v : α) :
    completion s p v = ancestorWork p v + p v + interference s p v := by
  classical
  have single : (∑ w ∈ (univ : Finset α), if w = v then p w else 0) = p v := by simp
  rw [← single]
  simp only [completion, ancestorWork, interference, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases he : w = v
  · subst w
    simp
  · by_cases ha : w ≤ v
    · have hs := s.respects w v ha
      have hlt : w < v := lt_of_le_of_ne ha he
      simp [he, ha, hs, hlt]
    · have hlt : ¬ w < v := fun h => ha h.le
      by_cases hs : s.order.le w v <;> simp [he, ha, hs, hlt]

/-- Real relative-margin deadlines agree exactly with the nonancestor bound. -/
theorem relative_margin_iff (s : Schedule α) (p : α → ℝ) (η : ℝ)
    (hη : 0 < 1 + η) (v : α) :
    completion s p v ≤ ancestorWork p v + (1 + 1 / (1 + η)) * p v ↔
      (1 + η) * interference s p v ≤ p v := by
  rw [completion_decomposition]
  have hdiv : interference s p v ≤ p v / (1 + η) ↔
      (1 + η) * interference s p v ≤ p v := by
    rw [le_div_iff₀ hη, mul_comm]
  rw [← hdiv]
  field_simp
  constructor <;> intro h <;> nlinarith

/-- An integral nonancestor total satisfies the strict packet bound exactly
when the finish time is at most `A + 2a - 1`. -/
theorem integer_packet_arithmetic (A a O : ℤ) :
    A + a + O ≤ A + 2 * a - 1 ↔ O < a := by omega

/-- The same integer packet equivalence expressed in real completion times. -/
theorem integer_packet_iff (s : Schedule α) (a : α → ℕ) (v : α) :
    completion s (fun w => (a w : ℝ)) v ≤
      ancestorWork (fun w => (a w : ℝ)) v + 2 * (a v : ℝ) - 1 ↔
    (∑ w ∈ (Finset.univ.filter (fun w => s.order.le w v ∧ ¬ w ≤ v)), a w) < a v := by
  classical
  rw [completion_decomposition]
  have castSum : interference s (fun w => (a w : ℝ)) v =
      ((∑ w ∈ (Finset.univ.filter (fun w => s.order.le w v ∧ ¬ w ≤ v)), a w : ℕ) : ℝ) := by
    simp [interference]
  rw [castSum]
  have numeric (n m : ℕ) (A : ℝ) :
      A + (m : ℝ) + (n : ℝ) ≤ A + 2 * (m : ℝ) - 1 ↔ n < m := by
    constructor
    · intro h
      have hh : (n : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast hh
    · intro h
      have hh : (n : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (Nat.add_one_le_iff.mpr h)
      linarith
  convert numeric
    (∑ w ∈ univ.filter (fun w => s.order.le w v ∧ ¬ w ≤ v), a w)
    (a v) (ancestorWork (fun w => (a w : ℝ)) v) using 1
  congr!

omit [Fintype α] in
/-- Strict ancestry is strict schedule precedence, so equal-deadline ties
really do put parents first. -/
theorem strict_precedence (s : Schedule α) {u v : α} (h : u < v) :
    s.order.lt u v := by
  rw [s.order.lt_iff_le_not_ge]
  refine ⟨s.respects u v h.le, ?_⟩
  intro hvu
  exact h.ne (s.order.le_antisymm u v (s.respects u v h.le) hvu)

/-- Target-only test for the real relative-margin condition. -/
theorem exists_relative_margin_iff (p : α → ℝ) (hp : ∀ v, 0 < p v)
    (η : ℝ) (hη : 0 < 1 + η) :
    (∃ s : Schedule α, ∀ v, (1 + η) * interference s p v ≤ p v) ↔
    DeadlineTest p (fun v => ancestorWork p v + (1 + 1 / (1 + η)) * p v) := by
  rw [← feasible_iff_deadlineTest _ _ hp]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun v => (relative_margin_iff s p η hη v).mpr (hs v)⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, fun v => (relative_margin_iff s p η hη v).mp (hs v)⟩

/-- Target-only test for strictly dominating earlier nonancestor packet widths. -/
theorem exists_integer_packet_order_iff (a : α → ℕ) (ha : ∀ v, 0 < a v) :
    (∃ s : Schedule α, ∀ v,
      (∑ w ∈ univ.filter (fun w => s.order.le w v ∧ ¬ w ≤ v), a w) < a v) ↔
    DeadlineTest (fun v => (a v : ℝ))
      (fun v => ancestorWork (fun w => (a w : ℝ)) v + 2 * (a v : ℝ) - 1) := by
  have hp : ∀ v, (0 : ℝ) < (a v : ℝ) := by intro v; exact_mod_cast ha v
  rw [← feasible_iff_deadlineTest _ _ hp]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun v => (integer_packet_iff s a v).mpr (hs v)⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, fun v => (integer_packet_iff s a v).mp (hs v)⟩

end ExactPath.DeadlineScheduling
