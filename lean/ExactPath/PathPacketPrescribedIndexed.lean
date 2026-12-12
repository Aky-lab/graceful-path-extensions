import ExactPath.PathPacketPrescribedLayouts
import ExactPath.PathPacketIndexedLayouts

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary
variable {h : ℕ} (Q : SimpleGraph (Fin (h+1))) [DecidableRel Q.Adj]
  (hQ : Q.IsTree) (order : Fin (h+1) → ℕ) (ho : ∀ i,2≤order i)
  (port : Fin (h+1) → Fin (h+1) → Bool)

/-- Automatic adjacency-derived parents; all roots and depth placements,
with the endpoint at each named incidence fixed by `port`. This decides the
packet scheme, not unrestricted graceful labelability. -/
def prescribedIndexed (a : ℕ) : Bool :=
  decide (∃ r : Fin (h+1), LayoutCode.decidePrescribed
    (OrderedPattern.Scheduling.computedEncoding Q hQ r) order ho port a=true)

def prescribedIndexedEventual : Bool :=
  decide (∃ r : Fin (h+1), LayoutCode.decidePrescribedEventual
    (OrderedPattern.Scheduling.computedEncoding Q hQ r) order ho port=true)

theorem prescribedIndexed_eq_true_iff (a : ℕ) :
    prescribedIndexed Q hQ order ho port a=true ↔
      ∃ r : Fin (h+1), ∃ l : NamedPathLayout
        (OrderedPattern.Scheduling.computedEncoding Q hQ r) order,
        l.PrescribedEnds _ order port ∧ l.Feasible _ order a := by
  simp only [prescribedIndexed,decide_eq_true_eq,LayoutCode.decidePrescribed_eq_true_iff]

theorem prescribedIndexed_stabilizes :
    Eventually (fun a => prescribedIndexed Q hQ order ho port a=
      prescribedIndexedEventual Q hQ order ho port) := by
  have hall := (eventually_forall_list (List.finRange (h+1)) _).mpr
    (fun r _ => LayoutCode.decidePrescribed_stabilizes
      (OrderedPattern.Scheduling.computedEncoding Q hQ r) order ho port)
  apply eventually_mono hall
  intro a ha
  simp only [prescribedIndexed,prescribedIndexedEventual]
  congr 1
  exact propext (exists_congr (fun r => by rw [ha r (List.mem_finRange r)]))

theorem prescribedIndexedEventual_correct :
    prescribedIndexedEventual Q hQ order ho port=true ↔
      Eventually (fun a => ∃ r : Fin (h+1), ∃ l : NamedPathLayout
        (OrderedPattern.Scheduling.computedEncoding Q hQ r) order,
        l.PrescribedEnds _ order port ∧ l.Feasible _ order a) := by
  constructor
  · intro ht
    obtain ⟨r,hr⟩ := (of_decide_eq_true ht)
    have he := (LayoutCode.decidePrescribedEventual_eq_true_iff
      (OrderedPattern.Scheduling.computedEncoding Q hQ r) order ho port).mp hr
    exact eventually_mono he (fun _ hh => ⟨r,hh⟩)
  · intro hp
    obtain ⟨N,hN⟩ := eventually_and hp (prescribedIndexed_stabilizes Q hQ order ho port)
    have ht := (prescribedIndexed_eq_true_iff Q hQ order ho port N).mpr (hN N le_rfl).1
    rw [(hN N le_rfl).2] at ht
    exact ht
end ExactPath.QuotientPacket
