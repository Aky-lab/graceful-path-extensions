import ExactPath.OrderedPatternFiniteChoices
import ExactPath.DeadlineScheduling

/-! # Actual rooted-tree side jobs and their scheduling interpretation -/
namespace ExactPath.OrderedPattern
namespace Scheduling
open scoped BigOperators
open DeadlineScheduling
variable {V : Type} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- A separate type avoids inheriting unrelated orders on undirected edges. -/
structure Job (G : SimpleGraph V) (side : G.edgeSet → Bool) (b : Bool) where
  edge : G.edgeSet
  onSide : side edge = b

namespace Job
variable {side : G.edgeSet → Bool} {b : Bool}
@[ext] theorem ext (x y : Job G side b) (h : x.edge = y.edge) : x = y := by
  cases x; cases y; simp_all

instance : Fintype (Job G side b) :=
  Fintype.ofEquiv {e : G.edgeSet // side e = b}
    { toFun := fun e => ⟨e.val, e.property⟩
      invFun := fun j => ⟨j.edge, j.onSide⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Job

variable {r : V} (E : RootedEdgeEncoding G r)

noncomputable def child (e : G.edgeSet) : {v : V // v ≠ r} := E.edgeEquiv.symm e

theorem child_edge (e : G.edgeSet) : E.edge (child E e) = e := E.edgeEquiv.apply_symm_apply e

theorem ancestry_iff (e f : G.edgeSet) :
    E.Ancestor (child E e).val (child E f).val ↔
      e = f ∨ StrictAncestor G r e.val f.val := by
  have ha := strictAncestor_iff_rooted_ancestor E (child E e) (child E f)
  rw [child_edge E e, child_edge E f] at ha
  rw [ha]
  constructor
  · intro h
    by_cases he : child E e = child E f
    · exact Or.inl (E.edgeEquiv.symm.injective he)
    · exact Or.inr ⟨he, h⟩
  · rintro (h | ⟨_, h⟩)
    · rw [h]
      exact .refl
    · exact h

/-- The scheduling precedence is the actual reflexive edge ancestry. -/
@[reducible] def jobOrder (side : G.edgeSet → Bool) (b : Bool) : PartialOrder (Job G side b) where
  le x y := E.Ancestor (child E x.edge).val (child E y.edge).val
  le_refl _ := .refl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm x y h h' := by
    apply Job.ext
    have he := E.rank_injective (le_antisymm (E.ancestor_rank_le h) (E.ancestor_rank_le h'))
    have he' : child E x.edge = child E y.edge := Subtype.ext he
    exact E.edgeEquiv.symm.injective he'

 theorem side_ancestor (side : G.edgeSet → Bool) (hs : RootSides G r side)
    (a : {v : V // v ≠ r}) {v : V} (h : E.Ancestor a.val v) :
    ∃ hv : v ≠ r, side (E.edge a) = side (E.edge ⟨v, hv⟩) := by
  induction h with
  | refl => exact ⟨a.property, rfl⟩
  | @tail q v h step ih =>
    obtain ⟨hq, heq⟩ := ih
    obtain ⟨hv, hp⟩ := step
    refine ⟨hv, heq.trans (hs (E.edge ⟨q,hq⟩) (E.edge ⟨v,hv⟩) q ?_ ?_ hq)⟩
    · simp [RootedEdgeEncoding.edge]
    · simp [RootedEdgeEncoding.edge, hp]

 include E in
 theorem side_strictAncestor (side : G.edgeSet → Bool) (hs : RootSides G r side)
    (e f : G.edgeSet) (h : StrictAncestor G r e.val f.val) : side e = side f := by
  have hh := (ancestry_iff E e f).mpr (Or.inr h)
  obtain ⟨hv, heq⟩ := side_ancestor E side hs (child E e) hh
  change side (E.edge (child E e)) = side (E.edge (child E f)) at heq
  simpa only [child_edge] using heq

end Scheduling
namespace Data
open Scheduling
variable {V : Type} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
variable (D : OrderedPattern.Data G) (E : RootedEdgeEncoding G D.root)

noncomputable def schedule (b : Bool) :
    @DeadlineScheduling.Schedule (Job G D.side b) (jobOrder E D.side b) := by
  letI := jobOrder E D.side b
  exact {
  order := LinearOrder.lift' (fun j => D.rank j.edge)
    (fun _ _ h => Job.ext _ _ (D.rank_injective h))
  respects x y h := by
    change D.rank x.edge ≤ D.rank y.edge
    rcases (ancestry_iff E x.edge y.edge).mp h with he | ha
    · rw [he]
    · exact (D.ancestor_before _ _ ha).le
  }

 theorem earlier_iff (b : Bool) (x y : Job G D.side b) :
    letI := jobOrder E D.side b;
    y.edge ∈ D.earlier x.edge ↔
      (D.schedule E b).order.le y x ∧
      ¬ (jobOrder E D.side b).le y x := by
  classical
  simp only [OrderedPattern.Data.earlier, Finset.mem_filter, Finset.mem_univ, true_and]
  change (D.side y.edge = D.side x.edge ∧ D.rank y.edge < D.rank x.edge ∧
    ¬ StrictAncestor G D.root y.edge.val x.edge.val) ↔
    D.rank y.edge ≤ D.rank x.edge ∧ ¬ E.Ancestor (child E y.edge).val (child E x.edge).val
  rw [ancestry_iff]
  have hs : D.side y.edge = D.side x.edge := y.onSide.trans x.onSide.symm
  constructor
  · rintro ⟨_,hr,hn⟩
    exact ⟨hr.le, fun h => h.elim (fun he => by rw [he] at hr; exact lt_irrefl _ hr) hn⟩
  · rintro ⟨hr,hn⟩
    refine ⟨hs, lt_of_le_of_ne hr ?_, fun h => hn (Or.inr h)⟩
    exact fun h => hn (Or.inl (D.rank_injective h))

 theorem interference_eq (b : Bool) (p : G.edgeSet → ℝ) (x : Job G D.side b) :
    @DeadlineScheduling.interference _ _ (jobOrder E D.side b)
      (D.schedule E b) (fun j => p j.edge) x = ∑ e ∈ D.earlier x.edge, p e := by
  classical
  unfold DeadlineScheduling.interference
  apply Finset.sum_bij (fun j _ => j.edge)
  · intro j hj
    exact (D.earlier_iff E b x j).mpr (Finset.mem_filter.mp hj).2
  · intro j hj k hk h
    exact Job.ext _ _ h
  · intro e he
    have hs : D.side e = b := (Finset.mem_filter.mp he).2.1.trans x.onSide
    let j : Job G D.side b := ⟨e,hs⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.earlier_iff E b x j).mp he⟩, rfl⟩
  · intros; rfl

/-- The actual relative margin is exactly the completion-time deadline on
both side schedules, not an assumed abstract nonancestor invariant. -/
theorem relativeMargin_iff_side_deadlines (p : G.edgeSet → ℝ) (eta : ℝ)
    (heta : 0 < 1 + eta) : D.RelativeMargin eta p ↔
    ∀ b : Bool, letI := jobOrder E D.side b;
      DeadlineScheduling.Feasible (D.schedule E b) (fun j => p j.edge)
        (fun j => DeadlineScheduling.ancestorWork (fun k : Job G D.side b => p k.edge) j +
          (1 + 1 / (1 + eta)) * p j.edge) := by
  constructor
  · intro h b j
    letI := jobOrder E D.side b
    apply (DeadlineScheduling.relative_margin_iff (D.schedule E b) _ eta heta j).mpr
    rw [D.interference_eq E]
    exact h j.edge
  · intro h e
    letI := jobOrder E D.side (D.side e)
    let j : Job G D.side (D.side e) := ⟨e, rfl⟩
    have hh := (DeadlineScheduling.relative_margin_iff (D.schedule E (D.side e))
      (fun k => p k.edge) eta heta j).mp (h (D.side e) j)
    rw [D.interference_eq E] at hh
    exact hh

/-- Each concrete Data margin implies the target-only effective-deadline tests. -/
theorem relativeMargin_deadlineTest (p : G.edgeSet → ℝ) (hp : ∀ e, 0 ≤ p e)
    (eta : ℝ) (heta : 0 < 1 + eta) (hm : D.RelativeMargin eta p) (b : Bool) :
    letI := jobOrder E D.side b;
    DeadlineScheduling.DeadlineTest (fun j : Job G D.side b => p j.edge)
      (fun j => DeadlineScheduling.ancestorWork (fun k : Job G D.side b => p k.edge) j +
        (1 + 1 / (1 + eta)) * p j.edge) := by
  letI := jobOrder E D.side b
  exact DeadlineScheduling.test_necessary (D.schedule E b) _ _
    (fun j => hp j.edge) ((D.relativeMargin_iff_side_deadlines E p eta heta).mp hm b)

end Data
end ExactPath.OrderedPattern
