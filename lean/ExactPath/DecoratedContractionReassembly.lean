import ExactPath.DecoratedContractionInflation

namespace ExactPath.DecoratedContraction
universe u

/-- The already-proved exact path subdivision is lifted to actual decorated
vertices. The spine isomorphism is constructed from group sums, not assumed. -/
noncomputable def decoratedReassembleIso (D : OrderedBranchPacketData) (central : D.E)
    (hc : D.parent central=none) (k : D.E → ℕ) (w : ∀ e,Fin (k e) → ℕ)
    (hw : ∀ e i,0<w e i)
    (hsum : ∀ e,∑i,w e i=PacketContraction.centralLengths D central e)
    (V : D.Vertex → Type u) (G : ∀ i,SimpleGraph (V i))
    (port : ∀ i j,D.graph.Adj i j → V i) :
    inflate ((PacketContraction.centralSkeleton D central hc).pieces k w hw)
      (fun x => V (PacketContraction.reassembleIso D central hc k w hw hsum x))
      (fun x => G (PacketContraction.reassembleIso D central hc k w hw hsum x))
      (fun x y h => port _ _ ((PacketContraction.reassembleIso D central hc k w hw hsum).map_adj_iff.mpr h)) ≃g
      inflate D.graph V G port :=
  inflateIso (PacketContraction.reassembleIso D central hc k w hw hsum) V G port

/-- Every old seed vertex is retained literally under the computed assembly. -/
noncomputable def retainedSeedVertices (D : OrderedBranchPacketData) (central : D.E)
    (hc : D.parent central=none) (k : D.E → ℕ) (w : ∀ e,Fin (k e) → ℕ)
    (hw : ∀ e i,0<w e i)
    (hsum : ∀ e,∑i,w e i=PacketContraction.centralLengths D central e)
    (V : D.Vertex → Type u) :
    (Σi : Option D.E,V (D.originalVertex i)) ↪
      (Σx,V (PacketContraction.reassembleIso D central hc k w hw hsum x)) :=
  ({ toFun := fun x => ⟨D.originalVertex x.1,x.2⟩
     inj' := by
       rintro ⟨i,x⟩ ⟨j,y⟩ h
       have hij := D.originalVertex.injective (congrArg Sigma.fst h)
       change i=j at hij
       subst j
       exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2) } :
       (Σi : Option D.E,V (D.originalVertex i)) ↪ Σx,V x).trans
    (Equiv.sigmaCongrLeft (PacketContraction.reassembleIso D central hc k w hw hsum).toEquiv).symm.toEmbedding

 theorem decoratedReassemble_retains_seed (D : OrderedBranchPacketData) (central : D.E)
    (hc : D.parent central=none) (k : D.E → ℕ) (w : ∀ e,Fin (k e) → ℕ)
    (hw : ∀ e i,0<w e i)
    (hsum : ∀ e,∑i,w e i=PacketContraction.centralLengths D central e)
    (V : D.Vertex → Type u) (G : ∀ i,SimpleGraph (V i))
    (port : ∀ i j,D.graph.Adj i j → V i) (i : Option D.E) (x : V (D.originalVertex i)) :
    decoratedReassembleIso D central hc k w hw hsum V G port
      (retainedSeedVertices D central hc k w hw hsum V ⟨i,x⟩)=⟨D.originalVertex i,x⟩ := by
  exact (Equiv.sigmaCongrLeft (PacketContraction.reassembleIso D central hc k w hw hsum).toEquiv).apply_symm_apply _

end ExactPath.DecoratedContraction
