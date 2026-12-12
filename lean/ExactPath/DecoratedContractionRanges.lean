import ExactPath.DecoratedContractionInflation

namespace ExactPath.DecoratedContraction
universe u v w

theorem range_preimage {A : Type u} {B : Type v} {C : Type w}
    (f : A → C) (g : B → C) (h : Set.range f=Set.range g) (a : A) : ∃ b,g b=f a := by
  change f a ∈ Set.range g
  rw [← h]
  exact ⟨a,rfl⟩

/-- Two literal induced realizations of the same vertices determine their
unique graph isomorphism, with the ambient vertex IDs unchanged. -/
noncomputable def equalRangeIso {A : Type u} {B : Type v} {C : Type w}
    {G : SimpleGraph A} {H : SimpleGraph B} {K : SimpleGraph C}
    (f : G ↪g K) (g : H ↪g K) (h : Set.range f=Set.range g) : G ≃g H where
  toEquiv := Equiv.ofBijective (fun a => Classical.choose (range_preimage f g h a)) (by
      constructor
      · intro a b hab
        have ha := Classical.choose_spec (range_preimage f g h a)
        have hb := Classical.choose_spec (range_preimage f g h b)
        apply f.injective
        exact ha.symm.trans ((congrArg g hab).trans hb)
      · intro b
        obtain ⟨a,ha⟩ := (range_preimage g f h.symm b)
        refine ⟨a,g.injective ?_⟩
        exact (Classical.choose_spec (range_preimage f g h a)).trans ha)
  map_rel_iff' := by
    intro a b
    have ha := Classical.choose_spec (range_preimage f g h a)
    have hb := Classical.choose_spec (range_preimage f g h b)
    change H.Adj (Classical.choose _) (Classical.choose _) ↔ G.Adj a b
    rw [← g.map_rel_iff,ha,hb,f.map_rel_iff]

 theorem equalRangeIso_commutes {A : Type u} {B : Type v} {C : Type w}
    {G : SimpleGraph A} {H : SimpleGraph B} {K : SimpleGraph C}
    (f : G ↪g K) (g : H ↪g K) (h : Set.range f=Set.range g) (a : A) :
    g (equalRangeIso f g h a)=f a :=
  Classical.choose_spec (range_preimage f g h a)


/-- The actual vertices of one packet form an induced copy of that component. -/
def packetEmbedding {I : Type u} (Q : SimpleGraph I) (V : I → Type v)
    (G : ∀ i,SimpleGraph (V i)) (p : QuotientPacket.Ports Q V) (i : I) :
    G i ↪g QuotientPacket.graph Q V G p where
  toFun := Sigma.mk i
  inj' := by intro a b h; exact eq_of_heq (Sigma.mk.inj h).2
  map_rel_iff' := by intro a b; exact QuotientPacket.graph_adj_same Q V G p i a b

end ExactPath.DecoratedContraction
