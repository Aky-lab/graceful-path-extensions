import ExactPath.PathPacketPrescribedIndexed

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary
namespace SignedOffsets
variable {h : ℕ} (d : Fin (h+1) → ℤ)

/-- A common executable anchor, computed from all absolute offsets. -/
def anchor : ℕ := (Finset.univ.sup (fun v => (d v).natAbs))+1

def base (v : Fin (h+1)) : ℕ := (2*(anchor d : ℤ)+d v).toNat

theorem anchor_lower (v : Fin (h+1)) : 2 ≤ 2*(anchor d : ℤ)+d v := by
  have hb : (d v).natAbs ≤ Finset.univ.sup (fun v => (d v).natAbs) :=
    Finset.le_sup (f := fun v => (d v).natAbs) (Finset.mem_univ v)
  have hn : -((d v).natAbs : ℤ) ≤ d v := by
    cases hv : d v <;> simp <;> omega
  unfold anchor
  omega

theorem base_cast (v : Fin (h+1)) : (base d v : ℤ)=2*(anchor d : ℤ)+d v := by
  exact Int.toNat_of_nonneg (by have := anchor_lower d v; omega)

theorem base_ge_two (v : Fin (h+1)) : 2 ≤ base d v := by
  have := base_cast d v
  have := anchor_lower d v
  omega

/-- Literal orders, with no asymptotic or parity approximation. -/
theorem order_identity (a : ℕ) (v : Fin (h+1)) :
    (2*a+base d v : ℤ)=2*((a+anchor d : ℕ) : ℤ)+d v := by
  rw [base_cast]
  push_cast
  ring

/-- Translation by a fixed natural anchor preserves eventual truth. -/
theorem eventually_shift_iff (A : ℕ) (P : ℕ → Prop) :
    Eventually (fun a => P (a+A)) ↔ Eventually P := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N+A,fun n hn => ?_⟩
    have hh := hN (n-A) (by omega)
    simpa only [Nat.sub_add_cancel (by omega : A≤n)] using hh
  · rintro ⟨N,hN⟩
    exact ⟨N,fun a ha => hN (a+A) (by omega)⟩

variable (Q : SimpleGraph (Fin (h+1))) [DecidableRel Q.Adj] (hQ : Q.IsTree)
  (port : Fin (h+1) → Fin (h+1) → Bool)

/-- Actual scheme semantics at original parameter `n`: above the anchor,
all roots and all depth placements of orders `2*n+d v` with prescribed
endpoint incidences. No assertion about other graceful constructions. -/
def SchemeAt (n : ℕ) : Prop :=
  ∃ a : ℕ, n=a+anchor d ∧ ∃ r : Fin (h+1), ∃ l : NamedPathLayout
    (OrderedPattern.Scheduling.computedEncoding Q hQ r) (base d),
    l.PrescribedEnds _ (base d) port ∧ l.Feasible _ (base d) a

/-- The finite test uses the tail where every component order is at least two. -/
def decideAt (n : ℕ) : Bool :=
  decide (anchor d≤n) && prescribedIndexed Q hQ (base d) (base_ge_two d) port (n-anchor d)

def decideEventual : Bool :=
  prescribedIndexedEventual Q hQ (base d) (base_ge_two d) port

theorem decideAt_correct (n : ℕ) :
    decideAt d Q hQ port n=true ↔ SchemeAt d Q hQ port n := by
  simp only [decideAt,Bool.and_eq_true,decide_eq_true_eq,
    prescribedIndexed_eq_true_iff,SchemeAt]
  constructor
  · rintro ⟨hn,hl⟩
    exact ⟨n-anchor d,(Nat.sub_add_cancel hn).symm,hl⟩
  · rintro ⟨a,rfl,hl⟩
    exact ⟨by omega,by simpa using hl⟩

theorem scheme_shift (a : ℕ) :
    SchemeAt d Q hQ port (a+anchor d) ↔ ∃ r : Fin (h+1), ∃ l : NamedPathLayout
      (OrderedPattern.Scheduling.computedEncoding Q hQ r) (base d),
      l.PrescribedEnds _ (base d) port ∧ l.Feasible _ (base d) a := by
  constructor
  · rintro ⟨b,hb,hl⟩
    have : a=b := by omega
    simpa [this] using hl
  · intro hl
    exact ⟨a,rfl,hl⟩

theorem decideEventual_correct :
    decideEventual d Q hQ port=true ↔ Eventually (SchemeAt d Q hQ port) := by
  rw [decideEventual,prescribedIndexedEventual_correct,
    ←eventually_shift_iff (anchor d) (SchemeAt d Q hQ port)]
  simp only [scheme_shift]

theorem stabilizes : Eventually (fun n => decideAt d Q hQ port n=
    decideEventual d Q hQ port) := by
  apply (eventually_shift_iff (anchor d) _).mp
  have hh := prescribedIndexed_stabilizes Q hQ (base d) (base_ge_two d) port
  apply eventually_mono hh
  intro a ha
  simpa [decideAt,decideEventual] using ha

end SignedOffsets
end ExactPath.QuotientPacket
