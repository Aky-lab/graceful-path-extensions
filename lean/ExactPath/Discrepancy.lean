import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite, cardinality-independent discrepancy bounds. No graph or seed
existence hypotheses enter this file. Lists retain multiplicity and identity. -/
namespace ExactPath.Discrepancy

/-- Sum over a prefix; indices beyond the length mean the whole list. -/
def prefixSum {α : Type*} (f : α → ℝ) (l : List α) (j : ℕ) : ℝ :=
  ((l.take j).map f).sum

@[simp] theorem prefixSum_zero {α : Type*} (f : α → ℝ) (l : List α) :
    prefixSum f l 0 = 0 := by simp [prefixSum]

@[simp] theorem prefixSum_cons_succ {α : Type*} (f : α → ℝ)
    (a : α) (l : List α) (j : ℕ) :
    prefixSum f (a :: l) (j+1) = f a + prefixSum f l j := by
  simp [prefixSum]

/-- Opposite signs prevent a step from increasing the maximum of the two
absolute values. This is the elementary balancing step. -/
theorem abs_add_le_of_opposite {s x C : ℝ} (hs : |s| ≤ C) (hx : |x| ≤ C)
    (hop : (0 ≤ s ∧ x ≤ 0) ∨ (s ≤ 0 ∧ 0 ≤ x)) : |s+x| ≤ C := by
  rw [abs_le] at hs hx ⊢
  rcases hop with h | h <;> constructor <;> linarith [h.1, h.2]

/-- A zero-sum residual list always has a step opposite to the current sum. -/
theorem exists_opposite {α : Type*} (f : α → ℝ) {l : List α} (hl : l ≠ [])
    {s : ℝ} (ht : s + (l.map f).sum = 0) :
    ∃ a ∈ l, (0 ≤ s ∧ f a ≤ 0) ∨ (s ≤ 0 ∧ 0 ≤ f a) := by
  by_cases hs : 0 ≤ s
  · have hsum : (l.map f).sum ≤ (l.map (fun _ => (0 : ℝ))).sum := by
      simp only [List.map_const', List.sum_replicate, nsmul_zero]
      linarith
    obtain ⟨a, ha, hx⟩ := List.exists_le_of_sum_le hl f (fun _ => 0) hsum
    exact ⟨a, ha, Or.inl ⟨hs, hx⟩⟩
  · have hsum : (l.map (fun _ => (0 : ℝ))).sum ≤ (l.map f).sum := by
      simp only [List.map_const', List.sum_replicate, nsmul_zero]
      linarith
    obtain ⟨a, ha, hx⟩ := List.exists_le_of_sum_le hl (fun _ => 0) f hsum
    exact ⟨a, ha, Or.inr ⟨le_of_not_ge hs, hx⟩⟩

/-- Construct an actual permutation, not a supplied-order hypothesis, with
all partial sums bounded by the single-step bound. A nonzero initial state
is allowed provided the final sum is zero. -/
theorem exists_balanced_perm_from {α : Type*} (f : α → ℝ) (l : List α)
    (s C : ℝ) (hs : |s| ≤ C) (hx : ∀ a ∈ l, |f a| ≤ C)
    (ht : s + (l.map f).sum = 0) :
    ∃ q : List α, q.Perm l ∧ ∀ j, |s + prefixSum f q j| ≤ C := by
  classical
  by_cases hl : l = []
  · subst l
    exact ⟨[], List.Perm.refl _, by simpa [prefixSum] using fun _ : ℕ => hs⟩
  · obtain ⟨a, ha, hop⟩ := exists_opposite f hl ht
    have hperm := List.perm_cons_erase ha
    have hs' : |s + f a| ≤ C := abs_add_le_of_opposite hs (hx a ha) hop
    have hx' : ∀ b ∈ l.erase a, |f b| ≤ C := by
      intro b hb
      exact hx b (List.mem_of_mem_erase hb)
    have ht' : s + f a + ((l.erase a).map f).sum = 0 := by
      have heq := (hperm.map f).sum_eq
      simp only [List.map_cons, List.sum_cons] at heq
      linarith
    obtain ⟨q, hq, hbound⟩ := exists_balanced_perm_from f (l.erase a) (s+f a) C hs' hx' ht'
    refine ⟨a :: q, (hq.cons a).trans hperm.symm, ?_⟩
    intro j
    cases j with
    | zero => simpa using hs
    | succ j => simpa [add_assoc] using hbound j
termination_by l.length
decreasing_by
  classical
  have hh := List.length_erase_of_mem ha
  have hn : l.length ≠ 0 := by simpa using hl
  omega

/-- Zero-sum real weights admit a permutation whose every prefix is bounded
independently of the number of terms. -/
theorem exists_balanced_perm {α : Type*} (f : α → ℝ) (l : List α)
    (C : ℝ) (hC : 0 ≤ C) (hx : ∀ a ∈ l, |f a| ≤ C)
    (ht : (l.map f).sum = 0) :
    ∃ q : List α, q.Perm l ∧ ∀ j, |prefixSum f q j| ≤ C := by
  simpa using exists_balanced_perm_from f l 0 C (by simpa using hC) hx (by simpa using ht)

/-- Reversing a pair changes its class-imbalance contribution from x to -x.
One of these choices keeps an already bounded sum bounded. -/
theorem exists_balanced_sign {s x C : ℝ} (hs : |s| ≤ C) (hx : |x| ≤ C) :
    |s+x| ≤ C ∨ |s-x| ≤ C := by
  by_cases hs0 : 0 ≤ s <;> by_cases hx0 : 0 ≤ x
  · right
    simpa [sub_eq_add_neg] using abs_add_le_of_opposite hs (by simpa using hx : |-x| ≤ C)
      (Or.inl ⟨hs0, by linarith⟩)
  · left
    exact abs_add_le_of_opposite hs hx (Or.inl ⟨hs0, le_of_not_ge hx0⟩)
  · left
    exact abs_add_le_of_opposite hs hx (Or.inr ⟨le_of_not_ge hs0, hx0⟩)
  · right
    simpa [sub_eq_add_neg] using abs_add_le_of_opposite hs (by simpa using hx : |-x| ≤ C)
      (Or.inr ⟨le_of_not_ge hs0, by linarith⟩)

/-- Flatten pairs without losing identities or duplicate occurrences. -/
def flattenPairs {α : Type*} (ps : List (α × α)) : List α :=
  ps.flatMap (fun p => [p.1, p.2])

@[simp] theorem flattenPairs_nil {α : Type*} : flattenPairs ([] : List (α × α)) = [] := rfl
@[simp] theorem flattenPairs_cons {α : Type*} (p : α × α) (ps : List (α × α)) :
    flattenPairs (p :: ps) = p.1 :: p.2 :: flattenPairs ps := rfl

/-- Contribution of a complete pair. -/
def pairSum {α : Type*} (f : α → ℝ) (p : α × α) : ℝ := f p.1 + f p.2

/-- A bound at completed pairs and a bound on the first step give a bound
at every prefix. The constant does not depend on the number of pairs. -/
theorem flattenPairs_prefix_bound {α : Type*} (f : α → ℝ)
    (ps : List (α × α)) (s C D : ℝ) (hD : 0 ≤ D)
    (hfirst : ∀ p ∈ ps, |f p.1| ≤ D)
    (hcomplete : ∀ j, |s + prefixSum (pairSum f) ps j| ≤ C) :
    ∀ j, |s + prefixSum f (flattenPairs ps) j| ≤ C + D := by
  induction ps generalizing s with
  | nil =>
    intro j
    have hs := hcomplete 0
    simp only [prefixSum_zero, add_zero] at hs
    simpa [prefixSum] using hs.trans (by linarith : C ≤ C+D)
  | cons p ps ih =>
    intro j
    have hs := hcomplete 0
    simp only [prefixSum_zero, add_zero] at hs
    rcases j with _ | (_ | j)
    · simpa using hs.trans (by linarith : C ≤ C+D)
    · simp only [flattenPairs_cons, prefixSum_cons_succ, prefixSum_zero, add_zero]
      exact (abs_add_le s (f p.1)).trans (add_le_add hs (hfirst p List.mem_cons_self))
    · have hr : ∀ k, |(s + pairSum f p) + prefixSum (pairSum f) ps k| ≤ C := by
        intro k
        simpa only [prefixSum_cons_succ, add_assoc] using hcomplete (k+1)
      have hi := ih (s+pairSum f p) (fun q hq => hfirst q (List.mem_cons_of_mem p hq)) hr j
      simpa only [flattenPairs_cons, prefixSum_cons_succ, pairSum, add_assoc] using hi

/-- Choose orientations one pair at a time. This choice has no effect on
pair sums, so it is independent of the width-balancing permutation. -/
theorem exists_oriented_pairs {α : Type*} (g : α → ℝ) (ps : List (α × α))
    (s C : ℝ) (hs : |s| ≤ C)
    (hp : ∀ p ∈ ps, |g p.2 - g p.1| ≤ C) :
    ∃ qs : List (α × α),
      List.Forall₂ (fun p q => q = p ∨ q = (p.2,p.1)) ps qs ∧
      ∀ j, |s + prefixSum (fun p => g p.2 - g p.1) qs j| ≤ C := by
  induction ps generalizing s with
  | nil => exact ⟨[], .nil, by simpa [prefixSum] using fun _ : ℕ => hs⟩
  | cons p ps ih =>
    have hh := hp p List.mem_cons_self
    have ht : ∀ q ∈ ps, |g q.2 - g q.1| ≤ C :=
      fun q hq => hp q (List.mem_cons_of_mem p hq)
    rcases exists_balanced_sign hs hh with h | h
    · obtain ⟨qs, hqs, hb⟩ := ih (s+(g p.2-g p.1)) h ht
      refine ⟨p :: qs, .cons (Or.inl rfl) hqs, ?_⟩
      intro j
      cases j with
      | zero => simpa using hs
      | succ j => simpa only [prefixSum_cons_succ, add_assoc] using hb j
    · have h' : |s+(g p.1-g p.2)| ≤ C := by
        have heq : s+(g p.1-g p.2) = s-(g p.2-g p.1) := by ring
        rw [heq]
        exact h
      obtain ⟨qs, hqs, hb⟩ := ih (s+(g p.1-g p.2)) h' ht
      refine ⟨(p.2,p.1) :: qs, .cons (Or.inr rfl) hqs, ?_⟩
      intro j
      cases j with
      | zero => simpa using hs
      | succ j => simpa only [prefixSum_cons_succ, add_assoc] using hb j

end ExactPath.Discrepancy
