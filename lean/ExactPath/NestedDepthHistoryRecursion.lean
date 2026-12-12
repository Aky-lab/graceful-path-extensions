import ExactPath.NestedDepthHistory
import ExactPath.NestedDepthRecursion

/-! The report's numerical maximum is exactly the maximum over actual graph
leaf deletions with the inherited compressed order. -/
namespace ExactPath.NestedDepth
open FiniteReport IntervalExperiment
open scoped Classical
set_option maxHeartbeats 0

/-- Every step removes an actual degree-one vertex and keeps the uniquely
inherited compressed rank order graceful. No alternate labeling is permitted. -/
inductive ActualHistory : ℕ → DepthOrder → ℕ → Prop
  | stop (n es) : ActualHistory n es 0
  | step {n es k} (h : Fin (n+2))
      (leaf : (sourceGraph (n+2) es).degree h=1)
      (graceful : IsGracefulOrder (sourceGraph (n+1) (eraseVertex es h.val)) (Equiv.refl _))
      (tail : ActualHistory n (eraseVertex es h.val) k) : ActualHistory (n+1) es (k+1)

theorem ActualHistory.checked {n es k} (hist : ActualHistory n es k) :
    Bounded (n+1) es → es.Nodup → es.length=n → n≤34 → CheckedHistory es k := by
  induction hist with
  | stop => intro _ _ _ _; exact .stop _
  | @step n es k h hl hg ht ih =>
    intro hb hn hlen hsmall
    have hd := (deletable_iff_actual es h hb hn hlen (by omega)).mpr ⟨hl,hg⟩
    have hchild : eraseVertex es h.val∈deletionChildren es := by
      apply List.mem_map.mpr
      refine ⟨h.val,?_,rfl⟩
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (by have := h.isLt; omega),hd⟩
    apply CheckedHistory.step hchild
    apply ih (erase_bounded h hb) (erase_nodup hn)
    · have := deletable_length hd; omega
    · omega

theorem CheckedHistory.actual {es k} (hist : CheckedHistory es k) :
    ∀ n, Bounded (n+1) es → es.Nodup → es.length=n → n≤34 → ActualHistory n es k := by
  induction hist with
  | stop => intro n _ _ _ _; exact .stop _ _
  | @step es child k hc ht ih =>
    intro n hb hn hlen hsmall
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hc
    have hh' := List.mem_filter.mp hh
    have hlt := List.mem_range.mp hh'.1
    have hd := hh'.2
    have hlength := deletable_length hd
    cases n with
    | zero => omega
    | succ n =>
      let hole : Fin (n+2) := ⟨h,by omega⟩
      have ha := (deletable_iff_actual es hole hb hn hlen (by omega)).mp hd
      apply ActualHistory.step hole ha.1 ha.2
      apply ih n (erase_bounded hole hb) (erase_nodup hn)
      · omega
      · omega

theorem actualHistory_iff_checked {n es k} (hb : Bounded (n+1) es)
    (hn : es.Nodup) (hlen : es.length=n) (hsmall : n≤34) :
    ActualHistory n es k ↔ CheckedHistory es k :=
  ⟨fun h=>h.checked hb hn hlen hsmall,fun h=>h.actual n hb hn hlen hsmall⟩

/-- Attainment and universal upper bound for genuine inherited graph histories. -/
theorem deletionDepth_actual_max {n es} (hb : Bounded (n+1) es)
    (hn : es.Nodup) (hlen : es.length=n) (hsmall : n≤34) :
    ActualHistory n es (deletionDepth es) ∧
      ∀ k, ActualHistory n es k → k≤deletionDepth es := by
  have hh := deletionDepth_is_max es
  refine ⟨(actualHistory_iff_checked hb hn hlen hsmall).mpr hh.1,?_⟩
  intro k hk
  exact hh.2 k ((actualHistory_iff_checked hb hn hlen hsmall).mp hk)

end ExactPath.NestedDepth
