import ExactPath.DecoratedContractionInflation

namespace ExactPath.DecoratedContraction
open QuotientPacket
universe u v w
variable {I : Type u} (Q : SimpleGraph I) (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (p : Ports Q V)

 theorem packet_adj_cases {x y : Σi,V i} (h : (QuotientPacket.graph Q V G p).Adj x y) :
    (∃ (i : I) (v z : V i),x=⟨i,v⟩ ∧ y=⟨i,z⟩ ∧ (G i).Adj v z) ∨
    (∃ e,x=p.left e ∧ y=p.right e) ∨ (∃ e,x=p.right e ∧ y=p.left e) := by
  change s(x,y) ∈ (QuotientPacket.graph Q V G p).edgeSet at h
  rw [graph_edgeSet] at h
  obtain ⟨a,ha⟩ := h
  cases a with
  | inl a =>
    rcases a with ⟨i,e,he⟩
    induction e using Sym2.inductionOn with
    | _ v z =>
      change s((⟨i,v⟩:Σi,V i),⟨i,z⟩)=s(x,y) at ha
      rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨i,v,z,rfl,rfl,he⟩
      · exact Or.inl ⟨i,z,v,rfl,rfl,he.symm⟩
  | inr e =>
    change s(p.left e,p.right e)=s(x,y) at ha
    rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨e,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨e,rfl,rfl⟩)

variable (W : (Σi,V i) → Type w) (H : ∀x,SimpleGraph (W x))
    (port : ∀x y,(QuotientPacket.graph Q V G p).Adj x y → W x)

def innerInflation (i : I) : SimpleGraph (Σv : V i,W ⟨i,v⟩) :=
  inflate (G i) (fun v => W ⟨i,v⟩) (fun v => H ⟨i,v⟩)
    (fun v z h => port ⟨i,v⟩ ⟨i,z⟩ ((QuotientPacket.inclusion Q V G p i).map_rel h))

def inflatedPorts : Ports Q (fun i => Σv : V i,W ⟨i,v⟩) where
  left e := ⟨(p.left e).1,⟨(p.left e).2,port _ _ (QuotientPacket.bridge Q V G p e)⟩⟩
  right e := ⟨(p.right e).1,⟨(p.right e).2,port _ _ (QuotientPacket.bridge Q V G p e).symm⟩⟩
  endpoints e := p.endpoints e

 theorem inflated_bridge_forward {x y : Σi,V i} (e : Q.edgeSet)
    (hx : x=p.left e) (hy : y=p.right e) (a : W x) (b : W y)
    (h : (QuotientPacket.graph Q V G p).Adj x y)
    (ha : a=port x y h) (hb : b=port y x h.symm) :
    (QuotientPacket.graph Q _ (innerInflation Q V G p W H port) (inflatedPorts Q V G p W port)).Adj
      ((Equiv.sigmaAssoc (fun i v => W ⟨i,v⟩)) ⟨x,a⟩)
      ((Equiv.sigmaAssoc (fun i v => W ⟨i,v⟩)) ⟨y,b⟩) := by
  subst x; subst y; subst a; subst b
  exact QuotientPacket.bridge Q _ _ _ e

/-- Regrouping a decorated spine into its pieces preserves every edge,
including the actual incidence-specific old ports. -/
def regroupIso :
    QuotientPacket.graph Q (fun i => Σv : V i,W ⟨i,v⟩)
      (innerInflation Q V G p W H port) (inflatedPorts Q V G p W port) ≃g
      inflate (QuotientPacket.graph Q V G p) W H port where
  toEquiv := (Equiv.sigmaAssoc (fun i v => W ⟨i,v⟩)).symm
  map_rel_iff' := by
    rintro ⟨i,⟨v,a⟩⟩ ⟨j,⟨z,b⟩⟩
    change (inflate (QuotientPacket.graph Q V G p) W H port).Adj ⟨⟨i,v⟩,a⟩ ⟨⟨j,z⟩,b⟩ ↔ _
    constructor
    · rintro (⟨h,ha⟩ | ⟨h,ha,hb⟩)
      · have hij := congrArg Sigma.fst h
        change i=j at hij
        subst j
        have hvz : v=z := eq_of_heq (Sigma.mk.inj h).2
        subst z
        exact (QuotientPacket.inclusion _ _ _ _ i).map_rel (Or.inl ⟨rfl,ha⟩)
      · rcases packet_adj_cases Q V G p h with ⟨l,x,y,hx,hy,hxy⟩ | ⟨e,hx,hy⟩ | ⟨e,hx,hy⟩
        · have hi := congrArg Sigma.fst hx
          have hj := congrArg Sigma.fst hy
          dsimp only at hi hj
          subst l; subst j
          have hv := eq_of_heq (Sigma.mk.inj hx).2
          have hz := eq_of_heq (Sigma.mk.inj hy).2
          subst x; subst y
          exact (QuotientPacket.inclusion _ _ _ _ i).map_rel (Or.inr ⟨hxy,ha,hb⟩)
        · exact inflated_bridge_forward Q V G p W H port e hx hy a b h ha hb
        · exact (inflated_bridge_forward Q V G p W H port e hy hx b a h.symm hb ha).symm
    · intro h
      rcases packet_adj_cases Q _ (innerInflation Q V G p W H port)
        (inflatedPorts Q V G p W port) h with ⟨l,x,y,hx,hy,hxy⟩ | ⟨e,hx,hy⟩ | ⟨e,hx,hy⟩
      · have hi := congrArg Sigma.fst hx
        have hj := congrArg Sigma.fst hy
        dsimp only at hi hj
        subst l; subst j
        have hv := eq_of_heq (Sigma.mk.inj hx).2
        have hz := eq_of_heq (Sigma.mk.inj hy).2
        subst x; subst y
        rcases hxy with ⟨h,hh⟩ | ⟨h,ha,hb⟩
        · change v=z at h
          subst z
          exact Or.inl ⟨rfl,hh⟩
        · exact Or.inr ⟨(QuotientPacket.inclusion _ _ _ _ i).map_rel h,ha,hb⟩
      · let flat := (Equiv.sigmaAssoc (fun i v => W ⟨i,v⟩)).symm
        have hh : (inflate (QuotientPacket.graph Q V G p) W H port).Adj
            (flat ((inflatedPorts Q V G p W port).left e)) (flat ((inflatedPorts Q V G p W port).right e)) :=
          Or.inr ⟨QuotientPacket.bridge Q V G p e,rfl,rfl⟩
        rw [← hx,← hy] at hh
        exact hh
      · let flat := (Equiv.sigmaAssoc (fun i v => W ⟨i,v⟩)).symm
        have hh : (inflate (QuotientPacket.graph Q V G p) W H port).Adj
            (flat ((inflatedPorts Q V G p W port).right e)) (flat ((inflatedPorts Q V G p W port).left e)) :=
          Or.inr ⟨(QuotientPacket.bridge Q V G p e).symm,rfl,rfl⟩
        rw [← hx,← hy] at hh
        exact hh

end ExactPath.DecoratedContraction
