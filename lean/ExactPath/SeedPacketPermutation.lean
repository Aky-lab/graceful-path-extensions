import ExactPath.DiscrepancyPortExistence
import ExactPath.StarConnectorTransportReindex

namespace ExactPath.NestedPacket
universe u
variable {h : ℕ} {R : Type u} {V : Fin h → Type u}

/-- Reindex the dependent seed family without changing any named vertex. -/
def seedPacketReindexIso (H : SimpleGraph R) (G : ∀ i, SimpleGraph (V i))
    (parent : Fin h → R) (mark : ∀ i,V i) (t : Fin h → ℕ)
    (hp : ∀ i,0<2*t i) (e : Equiv.Perm (Fin h)) :
    packetGraph (seedPacketVertex R (fun i => V (e i)) (fun i => t (e i)))
      (seedPacketGraph H (fun i => G (e i)) (fun i => mark (e i)) (fun i => t (e i)))
      (fun i => parent (e i)) (fun i => pendantTip (2*t (e i)) (hp (e i))) ≃g
    packetGraph (seedPacketVertex R V t) (seedPacketGraph H G mark t)
      parent (fun i => pendantTip (2*t i) (hp i)) := by
  let F : ∀ j, (seedPacketGraph H (fun i => G (e i)) (fun i => mark (e i))
      (fun i => t (e i)) j) ≃g
      (seedPacketGraph H G mark t (packetIndexPerm e j)) :=
    Fin.cases (SimpleGraph.Iso.refl)
      (fun _ => SimpleGraph.Iso.refl)
  exact (packetCongrIso F (fun i => parent (e i))
    (fun i => pendantTip (2*t (e i)) (hp (e i)))).trans
    (packetReindexIso (seedPacketVertex R V t) (seedPacketGraph H G mark t)
      parent (fun i => pendantTip (2*t i) (hp i)) e)

@[simp] theorem seedPacketReindexIso_root (H : SimpleGraph R) (G : ∀ i, SimpleGraph (V i))
    (parent : Fin h → R) (mark : ∀ i,V i) (t : Fin h → ℕ)
    (hp : ∀ i,0<2*t i) (e : Equiv.Perm (Fin h)) (x : R) :
    seedPacketReindexIso H G parent mark t hp e ⟨0,x⟩ = ⟨0,x⟩ := rfl

@[simp] theorem seedPacketReindexIso_arm (H : SimpleGraph R) (G : ∀ i, SimpleGraph (V i))
    (parent : Fin h → R) (mark : ∀ i,V i) (t : Fin h → ℕ)
    (hp : ∀ i,0<2*t i) (e : Equiv.Perm (Fin h)) (i : Fin h)
    (x : V (e i) ⊕ Fin (2*t (e i))) :
    seedPacketReindexIso H G parent mark t hp e ⟨i.succ,x⟩ = ⟨(e i).succ,x⟩ := rfl

variable {H : SimpleGraph R} {n₀ : ℕ} {G : ∀ i, SimpleGraph (V i)} {n : Fin h → ℕ}

def seedMarkedWidths (F₀ : AlphaLabeling H n₀) (f : ∀ i,AlphaLabeling (G i) (n i))
    (mark : ∀ i,V i) (t : Fin h → ℕ) : Fin (h+1) → ℕ :=
  Fin.cases F₀.cut (fun i => (f i).classSize (mark i)+t i)

def seedOtherWidths (F₀ : AlphaLabeling H n₀) (f : ∀ i,AlphaLabeling (G i) (n i))
    (mark : ∀ i,V i) (t : Fin h → ℕ) : Fin (h+1) → ℕ :=
  Fin.cases (n₀+1-F₀.cut) (fun i => n i+2*t i+1-((f i).classSize (mark i)+t i))

def seedParentSides (F₀ : AlphaLabeling H n₀) (parent : Fin h → R) : Fin (h+1) → Bool :=
  Fin.cases true (fun i => (F₀.toAlphaIndexing.vertex (parent i)).isLeft)

end ExactPath.NestedPacket
