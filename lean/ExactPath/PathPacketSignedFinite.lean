import ExactPath.PathPacketSignedOffsets

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary
namespace SignedOffsets
variable {h : ℕ} (d : Fin (h+1) → ℤ)

def physicalOrders (n : ℕ) (v : Fin (h+1)) : ℕ := (2*(n:ℤ)+d v).toNat

variable (Q : SimpleGraph (Fin (h+1))) [DecidableRel Q.Adj] (hQ : Q.IsTree)
  (port : Fin (h+1) → Fin (h+1) → Bool)

/-- Exact finite test, including valid cases below the conservative tail anchor.
Only a packet with fewer than two vertices is rejected before enumeration. -/
def decidePhysicalAt (n : ℕ) : Bool :=
  if hv : ∀ v,2≤physicalOrders d n v then
    prescribedIndexed Q hQ (physicalOrders d n) hv port 0
  else false

def PhysicalSchemeAt (n : ℕ) : Prop :=
  ∃ r : Fin (h+1), ∃ l : NamedPathLayout
    (OrderedPattern.Scheduling.computedEncoding Q hQ r) (physicalOrders d n),
    l.PrescribedEnds _ (physicalOrders d n) port ∧ l.Feasible _ (physicalOrders d n) 0

theorem decidePhysicalAt_correct (n : ℕ) :
    decidePhysicalAt d Q hQ port n=true ↔ PhysicalSchemeAt d Q hQ port n := by
  by_cases hv : ∀ v,2≤physicalOrders d n v
  · simp only [decidePhysicalAt,dif_pos hv,prescribedIndexed_eq_true_iff,PhysicalSchemeAt]
  · simp only [decidePhysicalAt,dif_neg hv,Bool.false_eq_true,false_iff]
    rintro ⟨r,l,_,_⟩
    apply hv
    intro v
    have hh := l.2.val.order_ge_two (l.1 v)
    rw [l.2.property] at hh
    simpa only [Equiv.symm_apply_apply] using hh

private theorem grow_order (order : Fin (h+1) → ℕ) (ho : ∀ i,2≤order i)
    (a : ℕ) (ha : ∀ i,2≤2*a+order i) :
    prescribedIndexed Q hQ (fun i=>2*a+order i) ha port 0=
      prescribedIndexed Q hQ order ho port a := by
  have hs (r : Fin (h+1)) (c : LayoutCode Q) :
      ((LayoutCode.scheme (OrderedPattern.Scheduling.computedEncoding Q hQ r)
        (fun i=>2*a+order i) ha c).grow 0) =
      (LayoutCode.scheme (OrderedPattern.Scheduling.computedEncoding Q hQ r)
        order ho c).grow a := by
    simp only [LayoutCode.scheme,NestedPathScheme.grow,Nat.mul_zero,Nat.zero_add]
  unfold prescribedIndexed LayoutCode.decidePrescribed
  simp only [hs]

theorem physicalOrders_shift (a : ℕ) :
    physicalOrders d (a+anchor d)=fun v=>2*a+base d v := by
  funext v
  have hh := order_identity d a v
  dsimp only [physicalOrders]
  omega

theorem decidePhysicalAt_shift (a : ℕ) :
    decidePhysicalAt d Q hQ port (a+anchor d)=
      prescribedIndexed Q hQ (base d) (base_ge_two d) port a := by
  have hv : ∀ v,2≤2*a+base d v := by
    intro v
    have := base_ge_two d v
    omega
  unfold decidePhysicalAt
  simp only [physicalOrders_shift,dif_pos hv]
  exact grow_order Q hQ port (base d) (base_ge_two d) a hv

/-- The unrestricted finite test has the same exact eventual answer as the
anchored algorithm; finite early behavior does not alter the boundary test. -/
theorem physical_stabilizes : Eventually (fun n => decidePhysicalAt d Q hQ port n=
    decideEventual d Q hQ port) := by
  apply (eventually_shift_iff (anchor d) _).mp
  have hh := prescribedIndexed_stabilizes Q hQ (base d) (base_ge_two d) port
  exact eventually_mono hh (fun a ha => (decidePhysicalAt_shift d Q hQ port a).trans ha)

theorem physical_eventual_correct :
    decideEventual d Q hQ port=true ↔ Eventually (PhysicalSchemeAt d Q hQ port) := by
  constructor
  · intro ht
    apply eventually_mono (physical_stabilizes d Q hQ port)
    intro n hn
    exact (decidePhysicalAt_correct d Q hQ port n).mp (hn.trans ht)
  · intro hp
    obtain ⟨N,hN⟩ := eventually_and hp (physical_stabilizes d Q hQ port)
    exact (hN N le_rfl).2.symm.trans
      ((decidePhysicalAt_correct d Q hQ port N).mpr (hN N le_rfl).1)

end SignedOffsets
end ExactPath.QuotientPacket
