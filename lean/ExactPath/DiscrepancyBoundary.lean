import ExactPath.DiscrepancyOrientation
import Mathlib.Data.Real.Archimedean

namespace ExactPath.Discrepancy

@[simp] theorem prefixSum_add {α : Type*} (f g : α → ℝ) (l : List α) (j : ℕ) :
    prefixSum (fun a => f a+g a) l j = prefixSum f l j+prefixSum g l j := by
  exact List.sum_map_add

@[simp] theorem prefixSum_neg {α : Type*} (f : α → ℝ) (l : List α) (j : ℕ) :
    prefixSum (fun a => -f a) l j = -prefixSum f l j := by
  unfold prefixSum
  induction l.take j with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

@[simp] theorem prefixSum_sub {α : Type*} (f g : α → ℝ) (l : List α) (j : ℕ) :
    prefixSum (fun a => f a-g a) l j = prefixSum f l j-prefixSum g l j := by
  simp only [sub_eq_add_neg,prefixSum_add,prefixSum_neg]

/-- Prefix measured from the other end equals total minus the complementary
forward prefix. This includes prefix lengths larger than the list. -/
theorem prefixSum_reverse {α : Type*} (f : α → ℝ) (l : List α) (j : ℕ) :
    prefixSum f l.reverse j = (l.map f).sum-prefixSum f l (l.length-j) := by
  have h := List.sum_take_add_sum_drop (l.map f) (l.length-j)
  simp only [← List.map_take, ← List.map_drop] at h
  simp only [prefixSum,List.take_reverse,List.map_reverse,List.sum_reverse]
  linarith

theorem prefixSum_eq_total {α : Type*} (f : α → ℝ) (l : List α) {j : ℕ}
    (hj : l.length ≤ j) : prefixSum f l j = (l.map f).sum := by
  simp [prefixSum,List.take_of_length_le hj]

/-- Ideal beginning of physical block j. The second half is the mirrored
list of ideal half-orders. -/
def idealBoundary {α : Type*} (w : α → ℝ) (l : List α) (j : ℕ) : ℝ :=
  prefixSum w (l++l.reverse) j

/-- Actual boundary: opposite blocks have equal and opposite width error. -/
def actualBoundary {α : Type*} (w e : α → ℝ) (l : List α) (j : ℕ) : ℝ :=
  prefixSum (fun a => w a+e a) l j +
  prefixSum (fun a => w a-e a) l.reverse (j-l.length)

theorem idealBoundary_formula {α : Type*} (w : α → ℝ) (l : List α) (j : ℕ)
    (hj : j ≤ 2*l.length) :
    idealBoundary w l j = if j ≤ l.length then prefixSum w l j
      else 2*(l.map w).sum-prefixSum w l (2*l.length-j) := by
  unfold idealBoundary
  have he : prefixSum w (l++l.reverse) j = prefixSum w l j+prefixSum w l.reverse (j-l.length) := by
    simp only [prefixSum,List.take_append,List.map_append,List.sum_append]
  rw [he]
  by_cases h : j ≤ l.length
  · simp [h,Nat.sub_eq_zero_of_le h]
  · rw [if_neg h,prefixSum_eq_total w l (by omega),prefixSum_reverse]
    have heq : l.length-(j-l.length) = 2*l.length-j := by omega
    rw [heq]
    ring

/-- Class errors do not accumulate when moving through the reflected half. -/
theorem actualBoundary_error {α : Type*} (w e : α → ℝ) (l : List α) (j : ℕ)
    (hj : j ≤ 2*l.length) :
    actualBoundary w e l j-idealBoundary w l j =
      if j ≤ l.length then prefixSum e l j else prefixSum e l (2*l.length-j) := by
  unfold actualBoundary
  rw [prefixSum_add,prefixSum_sub,idealBoundary_formula w l j hj]
  by_cases h : j ≤ l.length
  · simp [h,Nat.sub_eq_zero_of_le h]
  · rw [if_neg h,if_neg h,prefixSum_eq_total w l (by omega),
      prefixSum_eq_total e l (by omega),prefixSum_reverse,prefixSum_reverse]
    have heq : l.length-(j-l.length) = 2*l.length-j := by omega
    rw [heq]
    ring

/-- The same error bound holds in both physical orientations. Reversing
physical order negates each error and leaves the ideal palindrome unchanged. -/
theorem actualBoundary_error_both {α : Type*} (w e : α → ℝ) (l : List α)
    (C : ℝ) (he : ∀ j, |prefixSum e l j| ≤ C) (j : ℕ) (hj : j ≤ 2*l.length) :
    |actualBoundary w e l j-idealBoundary w l j| ≤ C ∧
    |actualBoundary w (fun a => -e a) l j-idealBoundary w l j| ≤ C := by
  constructor
  · rw [actualBoundary_error w e l j hj]
    split <;> exact he _
  · rw [actualBoundary_error w (fun a => -e a) l j hj]
    split <;> simpa using he _

/-- The length missing immediately outside the t innermost pieces. -/
def vacancy {α : Type*} (w : α → ℝ) (l : List α) (t : ℕ) : ℝ :=
  2*((l.drop (l.length-t)).map w).sum

theorem vacancy_formula {α : Type*} (w : α → ℝ) (l : List α) (t : ℕ) :
    vacancy w l t = 2*((l.map w).sum-prefixSum w l (l.length-t)) := by
  have h := List.sum_take_add_sum_drop (l.map w) (l.length-t)
  simp only [← List.map_take, ← List.map_drop] at h
  dsimp [vacancy,prefixSum]
  linarith

/-- Convert centered sums to the usual sum-minus-length-times-mean form. -/
theorem prefixSum_centered {α : Type*} (w : α → ℝ) (l : List α) (μ : ℝ)
    (j : ℕ) (hj : j ≤ l.length) :
    prefixSum (fun a => w a-μ) l j = prefixSum w l j-j*μ := by
  unfold prefixSum
  rw [sum_centered,List.length_take,Nat.min_eq_left hj]

/-- Sharp algebraic boundary identities used in U6. -/
theorem boundary_discrepancy_identity {α : Type*} (w : α → ℝ) (l : List α)
    (μ : ℝ) (t : ℕ) (ht : t ≤ l.length) :
    idealBoundary w l (2*t)-vacancy w l t =
      if 2*t ≤ l.length then
        prefixSum (fun a => w a-μ) l (2*t)-2*prefixSum (fun a => w a-μ) l l.length+
          2*prefixSum (fun a => w a-μ) l (l.length-t)
      else 2*prefixSum (fun a => w a-μ) l (l.length-t)-
        prefixSum (fun a => w a-μ) l (2*l.length-2*t) := by
  have ht' : 2*t ≤ 2*l.length := by omega
  have hcast : ((l.length-t : ℕ) : ℝ) = (l.length : ℝ)-t := by
    exact Nat.cast_sub ht
  rw [idealBoundary_formula w l (2*t) ht',vacancy_formula]
  by_cases h : 2*t ≤ l.length
  · rw [if_pos h,if_pos h,prefixSum_centered w l μ (2*t) h,
      prefixSum_centered w l μ l.length le_rfl,
      prefixSum_centered w l μ (l.length-t) (Nat.sub_le _ _),prefixSum_length]
    push_cast
    rw [hcast]
    ring
  · have hidx : 2*l.length-2*t ≤ l.length := by omega
    have hcast' : ((2*l.length-2*t : ℕ) : ℝ) = 2*(l.length : ℝ)-2*t := by
      rw [Nat.cast_sub ht']
      push_cast
      ring
    rw [if_neg h,if_neg h,prefixSum_centered w l μ (l.length-t) (Nat.sub_le _ _),
      prefixSum_centered w l μ (2*l.length-2*t) hidx,hcast,hcast']
    ring

/-- The actual finite list of all physical block widths. -/
def physicalBlocks {α : Type*} (w e : α → ℝ) (l : List α) : List ℝ :=
  l.map (fun a => w a+e a) ++ l.reverse.map (fun a => w a-e a)

theorem physicalBlocks_prefix {α : Type*} (w e : α → ℝ) (l : List α) (j : ℕ) :
    prefixSum id (physicalBlocks w e l) j = actualBoundary w e l j := by
  simp [physicalBlocks,actualBoundary,prefixSum,List.take_append,List.map_map,Function.comp_def]

theorem physicalBlocks_reverse {α : Type*} (w e : α → ℝ) (l : List α) :
    (physicalBlocks w e l).reverse = physicalBlocks w (fun a => -e a) l := by
  simp [physicalBlocks,List.reverse_append,sub_eq_add_neg]

/-- U6's ideal vacancy mismatch: 13D for all t, independently of h. -/
theorem idealBoundary_vacancy_bound {α : Type*} (w : α → ℝ) (l : List α)
    (μ D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ j, |prefixSum (fun a => w a-μ) l j| ≤ 3*D)
    (htotal : |(l.map (fun a => w a-μ)).sum| ≤ 2*D)
    (t : ℕ) (ht : t ≤ l.length) :
    |idealBoundary w l (2*t)-vacancy w l t| ≤ 13*D := by
  have h₁ := abs_le.mp (hp (2*t))
  have h₂ := abs_le.mp (hp (l.length-t))
  have h₃ := abs_le.mp (hp (2*l.length-2*t))
  have h₄ : |prefixSum (fun a => w a-μ) l l.length| ≤ 2*D := by simpa using htotal
  have h₅ := abs_le.mp h₄
  rw [boundary_discrepancy_identity w l μ t ht]
  split <;> rw [abs_le] <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₅.1,h₅.2]

/-- Both actual physical orientations satisfy the exact constant in U6. -/
theorem actualBoundary_vacancy_bound_both {α : Type*} (w e : α → ℝ) (l : List α)
    (μ D c : ℝ) (hD : 0 ≤ D)
    (hp : ∀ j, |prefixSum (fun a => w a-μ) l j| ≤ 3*D)
    (htotal : |(l.map (fun a => w a-μ)).sum| ≤ 2*D)
    (he : ∀ j, |prefixSum e l j| ≤ 3*c) (t : ℕ) (ht : t ≤ l.length) :
    |actualBoundary w e l (2*t)-vacancy w l t| ≤ 13*D+3*c ∧
    |actualBoundary w (fun a => -e a) l (2*t)-vacancy w l t| ≤ 13*D+3*c := by
  have hideal := idealBoundary_vacancy_bound w l μ D hD hp htotal t ht
  have herr := actualBoundary_error_both w e l (3*c) he (2*t) (by omega)
  constructor
  · exact (abs_sub_le _ _ _).trans (by linarith [herr.1])
  · exact (abs_sub_le _ _ _).trans (by linarith [herr.2])

/-- The integer safety allowance used by the connector construction. -/
noncomputable def boundaryAllowance (D c : ℝ) : ℕ := ⌈13*D+3*c+1⌉₊

/-- The ceil allowance follows with one full unit to spare; the statement
is about sums of the actual block lists, including their literal reversal. -/
theorem physicalBlocks_vacancy_ceil_both {α : Type*} (w e : α → ℝ) (l : List α)
    (μ D c : ℝ) (hD : 0 ≤ D)
    (hp : ∀ j, |prefixSum (fun a => w a-μ) l j| ≤ 3*D)
    (htotal : |(l.map (fun a => w a-μ)).sum| ≤ 2*D)
    (he : ∀ j, |prefixSum e l j| ≤ 3*c) (t : ℕ) (ht : t ≤ l.length) :
    |prefixSum id (physicalBlocks w e l) (2*t)-vacancy w l t| ≤ boundaryAllowance D c ∧
    |prefixSum id (physicalBlocks w e l).reverse (2*t)-vacancy w l t| ≤ boundaryAllowance D c := by
  have h := actualBoundary_vacancy_bound_both w e l μ D c hD hp htotal he t ht
  have hc := Nat.le_ceil (13*D+3*c+1)
  rw [physicalBlocks_prefix,physicalBlocks_reverse,physicalBlocks_prefix]
  dsimp [boundaryAllowance]
  constructor <;> linarith [h.1,h.2]

end ExactPath.Discrepancy
