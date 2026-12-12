import ExactPath.StarPreparation
import ExactPath.StarConnectorTransportStubs
import ExactPath.DistinguishedWidths

namespace ExactPath.StarConnector
universe u
namespace Preparation
variable {h : ℕ} {C D : Type u} {P : Fin h → Type u}
  [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
  {G : SimpleGraph C} {H : SimpleGraph D} {Q : ∀ i, SimpleGraph (P i)}
  {r₀ : C} {s₀ : D} {s : ∀ i, P i} {c L₀ : ℕ} {L : Fin h → ℕ}

abbrev Vertex (A : Preparation G H Q r₀ s₀ s c L₀ L) :=
  StarStubVertex C D P A.center.length A.distinguished.length (2*A.half)
    (fun i => (A.peripheral i).length) (fun i => 2*A.halves i)

def pieces (A : Preparation G H Q r₀ s₀ s c L₀ L) :
    ∀ i, SimpleGraph (A.Vertex i) :=
  starStubPieces G H Q r₀ s₀ s A.center.length A.distinguished.length (2*A.half)
    (fun i => (A.peripheral i).length) (fun i => 2*A.halves i)
    A.center.positive A.distinguished.positive (fun i => (A.peripheral i).positive)

def parent (A : Preparation G H Q r₀ s₀ s c L₀ L) (r : Fin h → C)
    (i : Fin h) : A.Vertex 0 := .inl (.inl (.inl (r i)))

def tip (A : Preparation G H Q r₀ s₀ s c L₀ L) (i : Fin h) : A.Vertex i.succ :=
  pendantEnd (pendantTip (A.peripheral i).length (A.peripheral i).positive) (2*A.halves i)

/-- Exact prepared graph, before any labeling or ordering is chosen. -/
def graph (A : Preparation G H Q r₀ s₀ s c L₀ L) (r : Fin h → C) :=
  packetGraph A.Vertex A.pieces (A.parent r) A.tip

/-- Bounded preparations add no padding and preserve all original lengths. -/
def graphIso (A : Preparation G H Q r₀ s₀ s c L₀ L) (r : Fin h → C) :
    A.graph r ≃g starConnectorGraph G H Q r₀ s₀ r s (L₀-1) (fun i => L i-1) := by
  have h₀ : A.distinguished.length+(A.center.length+2*A.half)=L₀-1 := by
    have := A.exact_distinguished
    omega
  have hi : (fun i => (A.peripheral i).length+2*A.halves i)=(fun i => L i-1) := by
    funext i
    have := A.exact_peripheral i
    omega
  have f := starStubPacketIso G H Q r₀ s₀ r s A.center.length A.distinguished.length
    (2*A.half) (fun i => (A.peripheral i).length) (fun i => 2*A.halves i)
    A.center.positive A.distinguished.positive (fun i => (A.peripheral i).positive)
  rw [h₀,hi] at f
  exact f

/-- The chosen distinguished piece has the required central-port window.
Its class width is explicit and its side choices do not depend on the long tail. -/
theorem exists_root_labeling (A : Preparation G H Q r₀ s₀ s c L₀ L) (E : ℕ)
    (hL₀ : 12*E+50*c+60≤L₀) :
    ∃ F : AlphaLabeling (A.pieces 0)
      ((Fintype.card C+A.center.length-1)+(Fintype.card D+A.distinguished.length-1)+2*A.half+1),
      F.cut=((Fintype.card C+A.center.length-1)+1-A.center.labeling.cut)+
        A.distinguished.labeling.cut+A.half ∧
      ∀ v : C,
        (F.low (.inl (.inl (.inl v))) ↔ ¬A.center.labeling.low (.inl v)) ∧
        E+2*c+3≤F.outward (.inl (.inl (.inl v))) ∧
        F.outward (.inl (.inl (.inl v)))≤E+4*c+3 := by
  have hc : Fintype.card C+A.center.length-1+1≤c := by
    have := A.center.order_le
    have := A.center.order_positive
    omega
  have hd : Fintype.card D+A.distinguished.length-1+1≤c := by
    have := A.distinguished.order_le
    have := A.distinguished.order_positive
    omega
  obtain ⟨F,hcut,hF⟩ := exists_distinguished_piece_bounded_with_cut
    A.center.labeling A.distinguished.labeling
    (pendantTip A.center.length A.center.positive)
    (pendantTip A.distinguished.length A.distinguished.positive)
    A.center.tip_low A.distinguished.tip_low c (E+3*c+3) A.half
    hc hd (by omega) (A.half_room E hL₀)
  refine ⟨F,hcut,?_⟩
  intro v
  have hv := hF (.inl v)
  have hb := distinguished_central_offset_bounds A.center.labeling
    (pendantTip A.center.length A.center.positive) (.inl v) c (E+3*c+3) hc
  have hbounds : E+2*c+3≤F.outward (.inl (.inl (.inl v))) ∧
      F.outward (.inl (.inl (.inl v)))≤E+4*c+3 := by omega
  exact ⟨hv.1,hbounds⟩

end Preparation
end ExactPath.StarConnector
