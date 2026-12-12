import ExactPath.DiscrepancyPortPacking
import ExactPath.PhysicalBlockPrefixes

namespace ExactPath.NestedPacket

theorem owner_boundary {h : ℕ} (a b : Fin (h+1) → ℕ) (t : Fin h) :
    ((physicalWidths a b).take (2*(t.val+1))).sum =
      portBoundary a b (evenBlockOwner t) true := by
  have hp := evenBlockOwner_position t
  unfold portBoundary
  by_cases he : ((evenBlockOwner t).val+1)%2=0
  · rw [if_pos he]
    have hi : 2*(t.val+1)=(evenBlockOwner t).succ.val := by
      simp only [Fin.val_succ] at hp ⊢
      omega
    rw [hi,physicalWidths_left_boundary]
    rfl
  · rw [if_neg he]
    have hi : 2*(t.val+1)=2*(h+1)-1-(evenBlockOwner t).succ.val := by
      simp only [Fin.val_succ] at hp ⊢
      omega
    rw [hi,physicalWidths_right_boundary]
    rfl

theorem owner_boundary_reverse {h : ℕ} (a b : Fin (h+1) → ℕ) (t : Fin h) :
    (((physicalWidths a b).reverse).take (2*(t.val+1))).sum =
      portBoundary a b (evenBlockOwner t) false := by
  rw [physicalWidths_reverse,owner_boundary]
  simp only [portBoundary,Bool.false_eq_true,if_false,if_true]

theorem vacancy_assignment_index {h : ℕ} (t : Fin h) :
    h+1-1-(physicalVacancyAssignment h (evenBlockOwner t)).castSucc.val=t.val+1 := by
  rw [physicalVacancyAssignment_owner]
  simp only [Fin.val_castSucc,Fin.val_rev]
  have := t.isLt
  omega

/-- The vacancy indexed by physical block `2(t+1)` is exactly its assigned
palette hole, including the reverse-index conversion. -/
theorem vacancy_owner_palette {h : ℕ} (n : Fin (h+1) → ℕ) (t : Fin h) :
    Discrepancy.vacancy (fun j : Fin (h+1) => (n j : ℝ)/2) (List.ofFn id)
      (t.val+1) =
      (innerOrder n (physicalVacancyAssignment h (evenBlockOwner t)).castSucc : ℝ) := by
  rw [← vacancy_assignment_index t]
  exact vacancy_eq_innerOrder n _

/-- Both physical prefix bounds give the exact natural boundary inequalities
needed by the fixed-seed existence theorem, for every parent orientation. -/
theorem portBoundary_bounds_of_physical {h : ℕ} (a b : Fin (h+1) → ℕ) (E : ℕ)
    (hb : ∀ t : Fin h,
      let d := Discrepancy.vacancy
        (fun j : Fin (h+1) => ((a j+b j : ℕ) : ℝ)/2) (List.ofFn id) (t.val+1)
      |(((physicalWidths a b).take (2*(t.val+1))).sum : ℝ)-d|≤E ∧
      |((((physicalWidths a b).reverse).take (2*(t.val+1))).sum : ℝ)-d|≤E)
    (i : Fin h) (parentLow : Bool) :
    let B := portBoundary a b i parentLow
    let d := innerOrder (fun j => a j+b j) (physicalVacancyAssignment h i).castSucc
    B≤d+E ∧ d≤B+E := by
  obtain ⟨t,rfl⟩ := (evenBlockOwnerEquiv h).surjective i
  change let B := portBoundary a b (evenBlockOwner t) parentLow
         let d := innerOrder (fun j => a j+b j) (physicalVacancyAssignment h (evenBlockOwner t)).castSucc
         B≤d+E ∧ d≤B+E
  have hh := hb t
  dsimp only at hh ⊢
  rw [vacancy_owner_palette,owner_boundary,owner_boundary_reverse] at hh
  cases parentLow with
  | true =>
    have hh' := abs_le.mp hh.1
    constructor
    · have he : (portBoundary a b (evenBlockOwner t) true : ℝ)≤
          innerOrder (fun j => a j+b j) (physicalVacancyAssignment h (evenBlockOwner t)).castSucc+E := by linarith [hh'.2]
      exact_mod_cast he
    · have he : (innerOrder (fun j => a j+b j) (physicalVacancyAssignment h (evenBlockOwner t)).castSucc : ℝ)≤
          portBoundary a b (evenBlockOwner t) true+E := by linarith [hh'.1]
      exact_mod_cast he
  | false =>
    have hh' := abs_le.mp hh.2
    constructor
    · have he : (portBoundary a b (evenBlockOwner t) false : ℝ)≤
          innerOrder (fun j => a j+b j) (physicalVacancyAssignment h (evenBlockOwner t)).castSucc+E := by linarith [hh'.2]
      exact_mod_cast he
    · have he : (innerOrder (fun j => a j+b j) (physicalVacancyAssignment h (evenBlockOwner t)).castSucc : ℝ)≤
          portBoundary a b (evenBlockOwner t) false+E := by linarith [hh'.1]
      exact_mod_cast he

end ExactPath.NestedPacket
