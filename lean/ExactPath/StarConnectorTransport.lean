import ExactPath.NestedPacketGraph
import ExactPath.ConnectorGraph
import ExactPath.TailConcatenation

namespace ExactPath
universe u v

/-- Componentwise transport of a packet preserves the prescribed bridge ports. -/
def packetMap {h : ℕ} {V : Fin (h+1) → Type u} {W : Fin (h+1) → Type v}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ i, SimpleGraph (W i)}
    (f : ∀ i, G i →g H i) (r : Fin h → V 0) (s : ∀ i : Fin h, V i.succ) :
    packetGraph V G r s →g packetGraph W H (fun i => f 0 (r i))
      (fun i => f i.succ (s i)) where
  toFun x := ⟨x.1, f x.1 x.2⟩
  map_rel' := by
    intro x y hxy
    change s(x,y) ∈ (packetGraph V G r s).edgeSet at hxy
    rw [packetGraph_edgeSet] at hxy
    obtain ⟨a, ha⟩ := hxy
    cases a with
    | inl a =>
      rcases a with ⟨i,e,he⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [packetEndpoints, Sym2.map_mk, Sym2.eq_iff] at ha
        rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (packetInclusion W H _ _ i).map_rel ((f i).map_rel he)
        · exact (packetInclusion W H _ _ i).map_rel ((f i).map_rel he.symm)
    | inr i =>
      simp only [packetEndpoints, Sym2.eq_iff] at ha
      rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact packetGraph_bridge W H _ _ i
      · exact (packetGraph_bridge W H _ _ i).symm

/-- No target graph isomorphism is assumed: these local isomorphisms induce it. -/
def packetCongrIso {h : ℕ} {V : Fin (h+1) → Type u} {W : Fin (h+1) → Type v}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ i, SimpleGraph (W i)}
    (f : ∀ i, G i ≃g H i) (r : Fin h → V 0) (s : ∀ i : Fin h, V i.succ) :
    packetGraph V G r s ≃g packetGraph W H (fun i => f 0 (r i))
      (fun i => f i.succ (s i)) where
  toEquiv := Equiv.sigmaCongrRight (fun i => (f i).toEquiv)
  map_rel_iff' := by
    intro x y
    constructor
    · intro hh
      have hh' := (packetMap (fun i => (f i).symm.toHom)
        (fun i => f 0 (r i)) (fun i => f i.succ (s i))).map_rel hh
      simpa [packetMap] using hh'
    · exact (packetMap (fun i => (f i).toHom) r s).map_rel

/-- Absorb a peripheral initial stub; reversal only renumbers internal vertices. -/
def connectorAbsorbRightIso {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B)
    (r : A) (s : B) (l k : ℕ) (hl : 0<l) :
    connectorGraph G (pendantGraph H s l) r (pendantTip l hl) k ≃g
      connectorGraph G H r s (l+k) :=
  ((connectorSwapIso G (pendantGraph H s l) r (pendantTip l hl) k).trans
    (connectorAbsorbLeftIso H G s r l k hl)).trans
      (connectorSwapIso H G s r (l+k))

/-- The two preparatory stubs are portions of the same exact connector. -/
def connectorAbsorbStubsIso {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B)
    (r : A) (s : B) (l q k : ℕ) (hl : 0<l) (hq : 0<q) :
    connectorGraph (pendantGraph G r l) (pendantGraph H s q)
      (pendantTip l hl) (pendantTip q hq) k ≃g
      connectorGraph G H r s (q+(l+k)) :=
  (connectorAbsorbLeftIso G (pendantGraph H s q) r (pendantTip q hq) l k hl).trans
    (connectorAbsorbRightIso G H r s q (l+k) hq)

@[simp] theorem connectorAbsorbStubsIso_central {A B : Type*}
    (G : SimpleGraph A) (H : SimpleGraph B) (r a : A) (s : B)
    (l q k : ℕ) (hl : 0<l) (hq : 0<q) :
    connectorAbsorbStubsIso G H r s l q k hl hq (.inl (.inl (.inl a))) =
      .inl (.inl a) := rfl

@[simp] theorem connectorAbsorbStubsIso_peripheral {A B : Type*}
    (G : SimpleGraph A) (H : SimpleGraph B) (r : A) (s b : B)
    (l q k : ℕ) (hl : 0<l) (hq : 0<q) :
    connectorAbsorbStubsIso G H r s l q k hl hq (.inl (.inr (.inl b))) =
      .inl (.inr b) := rfl

end ExactPath
