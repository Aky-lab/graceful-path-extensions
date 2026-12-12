import ExactPath.FiniteReportDepthData
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases

namespace ExactPath.NestedDepth
open FiniteReport
set_option maxHeartbeats 0

/-- A literal checked deletion history. There is no transition that permutes
ranks, reflects them, or substitutes another graceful labeling. -/
inductive CheckedHistory : DepthOrder → Nat → Prop
  | stop (es) : CheckedHistory es 0
  | step {es child k} : child∈deletionChildren es → CheckedHistory child k →
      CheckedHistory es (k+1)

theorem erase_length_partition (es : DepthOrder) (h : Nat) :
    (eraseVertex es h).length +
      (es.filter (fun e => e.1=h || e.2=h)).length=es.length := by
  unfold eraseVertex
  rw [List.length_map]
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h1 : e.1=h <;> by_cases h2 : e.2=h <;>
      simp [h1,h2] at * <;> omega

theorem child_length {es child : DepthOrder} (hc : child∈deletionChildren es) :
    child.length+1=es.length := by
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hc
  have hd := (List.mem_filter.mp hh).2
  have hd1 : (es.filter (fun e => e.1=h || e.2=h)).length=1 := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hd).1
  have hp := erase_length_partition es h
  omega

theorem CheckedHistory.length_le {es k} (h : CheckedHistory es k) : k≤es.length := by
  induction h with
  | stop => omega
  | step hc _ ih => have := child_length hc; omega

private theorem fold_max_property {P : Nat → Prop} {xs : List Nat} {a : Nat}
    (ha : P a) (hx : ∀x∈xs,P x) : P (xs.foldl max a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    apply ih
    · by_cases h : a≤x
      · rw [Nat.max_eq_right h]; exact hx x (by simp)
      · rw [Nat.max_eq_left (by omega)]; exact ha
    · intro y hy; exact hx y (by simp [hy])

private theorem fold_max_ge_start (xs : List Nat) (a : Nat) : a≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

private theorem fold_max_ge_member {xs : List Nat} {x : Nat} (h : x∈xs) (a : Nat) :
    x≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a x) (fold_max_ge_start ys (max a x))
    · exact ih h (max a y)

/-- Fuel bounds only the number of steps; every returned depth is attained by
an actual history of these checked literal child transitions. -/
theorem depthFuel_attained (fuel : Nat) (es : DepthOrder) :
    CheckedHistory es (deletionDepthFuel fuel es) ∧ deletionDepthFuel fuel es≤fuel := by
  induction fuel generalizing es with
  | zero => exact ⟨.stop es,Nat.le_refl 0⟩
  | succ fuel ih =>
    apply fold_max_property (P:=fun k => CheckedHistory es k ∧ k≤fuel+1)
    · exact ⟨.stop es,Nat.zero_le _⟩
    · intro k hk
      obtain ⟨child,hc,rfl⟩ := List.mem_map.mp hk
      have hh := ih child
      constructor
      · simpa only [Nat.add_comm] using CheckedHistory.step hc hh.1
      · omega

/-- Every history fitting the available fuel is bounded by the computed max. -/
theorem CheckedHistory.le_depthFuel {es k} (hh : CheckedHistory es k) :
    ∀ fuel, k≤fuel → k≤deletionDepthFuel fuel es := by
  induction hh with
  | stop => intro fuel _; exact Nat.zero_le _
  | @step es child k hc hh ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hcdepth := ih fuel (by omega)
      have hm : 1+deletionDepthFuel fuel child ∈
          (deletionChildren es).map (fun c => 1+deletionDepthFuel fuel c) :=
        List.mem_map.mpr ⟨child,hc,rfl⟩
      have hmax := fold_max_ge_member hm 0
      change k+1≤((deletionChildren es).map
        (fun c => 1+deletionDepthFuel fuel c)).foldl max 0
      omega

/-- Exact extremal meaning of the finite recursion, not merely a positive
witness or a bound on one preselected chain. -/
theorem deletionDepth_is_max (es : DepthOrder) :
    CheckedHistory es (deletionDepth es) ∧
      ∀ k, CheckedHistory es k → k≤deletionDepth es := by
  refine ⟨(depthFuel_attained es.length es).1,?_⟩
  intro k hk
  exact hk.le_depthFuel es.length hk.length_le

#print axioms deletionDepth_is_max
end ExactPath.NestedDepth
