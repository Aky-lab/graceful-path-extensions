import ExactPath.DiscrepancyPortRealization
import ExactPath.DiscrepancyPortBoundary

namespace ExactPath.NestedPacket
universe u
open scoped BigOperators

variable {h : ℕ} {R : Type u} {H : SimpleGraph R} {n₀ : ℕ}
  {V : Fin h → Type u} {G : ∀ i, SimpleGraph (V i)} {n : Fin h → ℕ}

def seedPacketVertex (R : Type u) (V : Fin h → Type u) (t : Fin h → ℕ) :
    Fin (h+1) → Type u := Fin.cases R (fun i => V i ⊕ Fin (2*t i))

def seedPacketGraph (H : SimpleGraph R) (G : ∀ i, SimpleGraph (V i))
    (mark : ∀ i,V i) (t : Fin h → ℕ) : ∀ j, SimpleGraph (seedPacketVertex R V t j) :=
  Fin.cases H (fun i => pendantGraph (G i) (mark i) (2*t i))

def seedPacketLow (F₀ : AlphaLabeling H n₀) (f : ∀ i,AlphaLabeling (G i) (n i))
    (parent : Fin h → R) (mark : ∀ i,V i) (t : Fin h → ℕ) : Fin (h+1) → ℕ :=
  Fin.cases F₀.cut (fun i => prescribedLowWidth (f i) (mark i) (t i)
    (Discrepancy.tipLow (i.val+1) ((F₀.toAlphaIndexing.vertex (parent i)).isLeft)))

def seedPacketHigh (F₀ : AlphaLabeling H n₀) (f : ∀ i,AlphaLabeling (G i) (n i))
    (parent : Fin h → R) (mark : ∀ i,V i) (t : Fin h → ℕ) : Fin (h+1) → ℕ :=
  Fin.cases (n₀+1-F₀.cut) (fun i => prescribedHighWidth (f i) (mark i) (t i)
    (Discrepancy.tipLow (i.val+1) ((F₀.toAlphaIndexing.vertex (parent i)).isLeft)))

/-- Fixed seed graphs and half-lengths suffice: endpoint labelings are produced
inside the theorem. The remaining numerical input is the physical boundary error. -/
theorem exists_seed_packet_graceful
    (F₀ : AlphaLabeling H n₀) (f : ∀ i,AlphaLabeling (G i) (n i))
    (parent : Fin h → R) (mark : ∀ i,V i) (t : Fin h → ℕ) (E c : ℕ)
    (hn : ∀ i,n i+1≤c)
    (hxlo : ∀ i,E+2*c+3≤F₀.outward (parent i))
    (hxhi : ∀ i,F₀.outward (parent i)≤E+4*c+3)
    (hW : ∀ i,4*E+9*c+8≤(f i).classSize (mark i)+t i)
    (hB : ∀ i,
      let a := seedPacketLow F₀ f parent mark t
      let b := seedPacketHigh F₀ f parent mark t
      let B := portBoundary a b i (F₀.toAlphaIndexing.vertex (parent i)).isLeft
      let d := innerOrder (fun j => a j+b j) (physicalVacancyAssignment h i).castSucc
      B≤d+E ∧ d≤B+E) :
    ∃ hp : ∀ i,0<2*t i,
      Graceful (packetGraph (seedPacketVertex R V t) (seedPacketGraph H G mark t)
        parent (fun i => pendantTip (2*t i) (hp i))) := by
  classical
  let a := seedPacketLow F₀ f parent mark t
  let b := seedPacketHigh F₀ f parent mark t
  let side := fun i => (F₀.toAlphaIndexing.vertex (parent i)).isLeft
  let d := fun i => innerOrder (fun j => a j+b j) (physicalVacancyAssignment h i).castSucc
  let B := fun i => portBoundary a b i (side i)
  have hex : ∀ i, ∃ ρ : ℕ, B i+ρ=F₀.outward (parent i)+d i ∧
      2*c+3≤ρ ∧ ρ≤2*E+4*c+3 := by
    intro i
    exact Discrepancy.exists_port_margin E c (F₀.outward (parent i)) (B i) (d i)
      (hxlo i) (hxhi i) (hB i).1 (hB i).2
  choose ρ he hlo hhi using hex
  have hroom := fun i => Discrepancy.prescribed_port_room (f i) (mark i) E c
    ((f i).classSize (mark i)+t i) (ρ i) (hn i) (hlo i) (hhi i) (hW i)
  have hlocal := fun i => exists_prescribed_index_port (f i) (mark i) (t i) (ρ i)
    (hroom i).1 (hroom i).2 (Discrepancy.tipLow (i.val+1) (side i))
    (decide ((i.val+1)%2=0))
  choose hp F hs hw ho using hlocal
  let allF : ∀ j,AlphaIndexing (seedPacketGraph H G mark t j) (a j) (b j) :=
    Fin.cases F₀.toAlphaIndexing F
  let tip : ∀ i, V i ⊕ Fin (2*t i) := fun i => pendantTip (2*t i) (hp i)
  refine ⟨hp,?_,?_⟩
  · exact (∑ j,(a j+b j))-1
  · refine ⟨gracefulPackingOfMargins allF parent tip ρ ?_ ?_ ?_ ?_⟩
    · intro i
      exact hs i
    · intro i
      have hiw : indexedClassSize ((allF i.succ).vertex (tip i))=
          (f i).classSize (mark i)+t i := hw i
      change classIndex ((F i).vertex (tip i)) = _
      rw [ho i,hiw]
      simp
    · intro i
      change ρ i < indexedClassSize ((F i).vertex (tip i))
      rw [hw i]
      have := hroom i
      omega
    · intro i
      change B i+ρ i=classIndex (F₀.toAlphaIndexing.vertex (parent i))+d i
      rw [AlphaLabeling.toAlphaIndexing_outward]
      exact he i

end ExactPath.NestedPacket
