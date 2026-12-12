import ExactPath.PathPacketAllLayoutsDecision
import ExactPath.OrderedSchedulingIndexedTarget

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary

variable {h : ℕ} (Q : SimpleGraph (Fin (h+1))) [DecidableRel Q.Adj]
  (hQ : Q.IsTree) (order : Fin (h+1) → ℕ) (ho : ∀ i,2≤order i)

/-- Bare finite-graph input: search every root and every named layout. Parents
and their terminating ranks are constructed from adjacency, not supplied. -/
def indexedLayouts (a : ℕ) : Bool :=
  decide (∃ r : Fin (h+1), LayoutCode.decideAny
    (OrderedPattern.Scheduling.computedEncoding Q hQ r) order ho a=true)

/-- Bare finite-graph eventual test over every root and every named layout. -/
def indexedLayoutsEventual : Bool :=
  decide (∃ r : Fin (h+1), LayoutCode.decideAnyEventual
    (OrderedPattern.Scheduling.computedEncoding Q hQ r) order ho=true)

theorem indexedLayouts_eq_true_iff (a : ℕ) :
    indexedLayouts Q hQ order ho a=true ↔
      ∃ r : Fin (h+1), ∃ l : NamedPathLayout
        (OrderedPattern.Scheduling.computedEncoding Q hQ r) order,
        NamedPathLayout.Feasible _ order l a := by
  simp only [indexedLayouts,decide_eq_true_eq,LayoutCode.decideAny_eq_true_iff]

theorem indexedLayoutsEventual_eq_true_iff :
    indexedLayoutsEventual Q hQ order ho=true ↔
      ∃ r : Fin (h+1), Eventually (fun a => ∃ l : NamedPathLayout
        (OrderedPattern.Scheduling.computedEncoding Q hQ r) order,
        NamedPathLayout.Feasible _ order l a) := by
  simp only [indexedLayoutsEventual,decide_eq_true_eq,LayoutCode.decideAnyEventual_eq_true_iff]

/-- The finite yes/no test really stabilizes to the computed eventual answer. -/
theorem indexedLayouts_stabilizes :
    Eventually (fun a => indexedLayouts Q hQ order ho a=
      indexedLayoutsEventual Q hQ order ho) := by
  classical
  have he (r : Fin (h+1)) := NamedPathLayout.all_layouts_all_or_none
    (OrderedPattern.Scheduling.computedEncoding Q hQ r) order
  by_cases ht : indexedLayoutsEventual Q hQ order ho=true
  · obtain ⟨r,hr⟩ := (indexedLayoutsEventual_eq_true_iff Q hQ order ho).mp ht
    apply eventually_mono hr
    intro a ha
    rw [ht]
    exact (indexedLayouts_eq_true_iff Q hQ order ho a).mpr ⟨r,ha⟩
  · have hn (r : Fin (h+1)) : Eventually (fun a => ¬∃ l : NamedPathLayout
        (OrderedPattern.Scheduling.computedEncoding Q hQ r) order,
        NamedPathLayout.Feasible _ order l a) := by
      apply (he r).resolve_left
      intro hp
      exact ht ((indexedLayoutsEventual_eq_true_iff Q hQ order ho).mpr ⟨r,hp⟩)
    have hall := (eventually_forall_list (List.finRange (h+1)) _).mpr (fun r _ => hn r)
    apply eventually_mono hall
    intro a ha
    rw [Bool.eq_false_iff.mpr ht,Bool.eq_false_iff]
    intro hp
    obtain ⟨r,hr⟩ := (indexedLayouts_eq_true_iff Q hQ order ho a).mp hp
    exact ha r (List.mem_finRange r) hr


/-- Full eventual correctness permits the root/layout to vary with the growth
parameter. Finiteness and the proved stabilization require no search oracle. -/
theorem indexedLayoutsEventual_correct :
    indexedLayoutsEventual Q hQ order ho=true ↔
      Eventually (fun a => ∃ r : Fin (h+1), ∃ l : NamedPathLayout
        (OrderedPattern.Scheduling.computedEncoding Q hQ r) order,
        NamedPathLayout.Feasible _ order l a) := by
  constructor
  · intro ht
    obtain ⟨r,hr⟩ := (indexedLayoutsEventual_eq_true_iff Q hQ order ho).mp ht
    exact eventually_mono hr (fun _ hh => ⟨r,hh⟩)
  · intro hp
    obtain ⟨N,hN⟩ := eventually_and hp (indexedLayouts_stabilizes Q hQ order ho)
    have ht := (indexedLayouts_eq_true_iff Q hQ order ho N).mpr (hN N le_rfl).1
    rw [(hN N le_rfl).2] at ht
    exact ht

end ExactPath.QuotientPacket
