import ExactPath.TailGraph
import ExactPath.Transform

/-! Literal connectors between two disjoint cores. The parameter counts internal vertices. -/
namespace ExactPath
universe u v
variable {V : Type u} {W : Type v}

/-- Isomorphism transport of a literal single bridge. -/
def bridgeGraphCongr {V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {G' : SimpleGraph V'} {H' : SimpleGraph W'} (i : G ≃g G') (j : H ≃g H')
    (r : V) (s : W) : bridgeGraph G H r s ≃g bridgeGraph G' H' (i r) (j s) where
  toEquiv := Equiv.sumCongr i.toEquiv j.toEquiv
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [i.map_rel_iff, j.map_rel_iff,
      i.injective.eq_iff, j.injective.eq_iff]

/-- Keep two cores and join their marks by exactly `k+1` edges. -/
def connectorGraph (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (s : W) (k : ℕ) :
    SimpleGraph ((V ⊕ W) ⊕ Fin k) where
  Adj
    | .inl (.inl a), .inl (.inl b) => G.Adj a b
    | .inl (.inr a), .inl (.inr b) => H.Adj a b
    | .inl (.inl a), .inl (.inr b) => k=0 ∧ a=r ∧ b=s
    | .inl (.inr a), .inl (.inl b) => k=0 ∧ b=r ∧ a=s
    | .inl (.inl a), .inr j => a=r ∧ j.val=0
    | .inr i, .inl (.inl b) => b=r ∧ i.val=0
    | .inl (.inr a), .inr j => a=s ∧ j.val+1=k
    | .inr i, .inl (.inr b) => b=s ∧ i.val+1=k
    | .inr i, .inr j => (SimpleGraph.pathGraph k).Adj i j
  symm := by
    intro a b
    rcases a with (a|a)|a <;> rcases b with (b|b)|b <;> simp_all [SimpleGraph.adj_comm]
  loopless := ⟨by intro a; rcases a with (a|a)|a <;> simp⟩

/-- Place the left tail first and then the reversed right tail. -/
def connectorVertexEquiv (V : Type u) (W : Type v) (l k : ℕ) :
    (V ⊕ Fin l) ⊕ (W ⊕ Fin k) ≃ (V ⊕ W) ⊕ Fin (l+k) :=
  (Equiv.sumSumSumComm V (Fin l) W (Fin k)).trans
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv))

@[simp] theorem connectorVertexEquiv_left (l k : ℕ) (a : V) :
    connectorVertexEquiv V W l k (.inl (.inl a))=.inl (.inl a) := rfl
@[simp] theorem connectorVertexEquiv_right (l k : ℕ) (a : W) :
    connectorVertexEquiv V W l k (.inr (.inl a))=.inl (.inr a) := rfl
@[simp] theorem connectorVertexEquiv_leftTail (l k : ℕ) (i : Fin l) :
    connectorVertexEquiv V W l k (.inl (.inr i))=.inr (i.castAdd k) := rfl
@[simp] theorem connectorVertexEquiv_rightTail (l k : ℕ) (i : Fin k) :
    connectorVertexEquiv V W l k (.inr (.inr i))=.inr (i.rev.natAdd l) := rfl

/-- Joining the two far tips is exactly the intended connector, preserving
all old vertices and retaining precisely the two disjoint tails. -/
def pendantJoinConnectorIso (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) (l k : ℕ) (hl : 0<l) (hk : 0<k) :
    bridgeGraph (pendantGraph G r l) (pendantGraph H s k)
      (pendantTip l hl) (pendantTip k hk) ≃g connectorGraph G H r s (l+k) where
  toEquiv := connectorVertexEquiv V W l k
  map_rel_iff' := by
    intro a b
    rcases a with (a|a)|(a|a) <;> rcases b with (b|b)|(b|b) <;>
      simp [connectorVertexEquiv, pendantGraph, connectorGraph,
        pendantTip, pathLast, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    all_goals omega

/-- Reverse a connector and exchange its two cores. -/
def connectorSwapIso (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) (k : ℕ) :
    connectorGraph G H r s k ≃g connectorGraph H G s r k where
  toEquiv := Equiv.sumCongr (Equiv.sumComm V W) Fin.revPerm
  map_rel_iff' := by
    intro a b
    rcases a with (a|a)|a <;> rcases b with (b|b)|b <;>
      simp [connectorGraph, SimpleGraph.pathGraph_adj, and_comm]
    all_goals omega

/-- Absorb an existing left pendant path into the connector's internal vertices. -/
def connectorAbsorbLeftEquiv (V : Type u) (W : Type v) (l k : ℕ) :
    ((V ⊕ Fin l) ⊕ W) ⊕ Fin k ≃ (V ⊕ W) ⊕ Fin (l+k) :=
  ((Equiv.sumAssoc (V ⊕ Fin l) W (Fin k)).trans
    (Equiv.sumSumSumComm V (Fin l) W (Fin k))).trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)

def connectorAbsorbLeftIso (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) (l k : ℕ) (hl : 0<l) :
    connectorGraph (pendantGraph G r l) H (pendantTip l hl) s k ≃g
      connectorGraph G H r s (l+k) where
  toEquiv := connectorAbsorbLeftEquiv V W l k
  map_rel_iff' := by
    intro a b
    rcases a with ((a|a)|a)|a <;> rcases b with ((b|b)|b)|b <;>
      simp [connectorAbsorbLeftEquiv, connectorGraph, pendantGraph, pendantTip,
        pathLast, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    all_goals
      try have ha := a.isLt
      try have hb := b.isLt
      try omega
    all_goals
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨by omega, by omega, h1⟩
      · rintro ⟨h0,h1,h2⟩
        exact ⟨h2, by omega⟩

end ExactPath
