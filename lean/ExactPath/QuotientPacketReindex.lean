import ExactPath.Transform
import ExactPath.QuotientPacketGraph
import ExactPath.QuotientPacketDepth

namespace ExactPath.QuotientPacket

universe u v w
variable {I : Type u} {J : Type v} (Q : SimpleGraph I) (d : I ≃ J)
  (V : I → Type w) (G : ∀ i, SimpleGraph (V i)) (p : Ports Q V)

/-- The actual quotient, enumerated by any chosen equivalence. -/
def reindexedQuotient : SimpleGraph J := Q.comap d.symm

def quotientIso : reindexedQuotient Q d ≃g Q where
  toEquiv := d.symm
  map_rel_iff' := by intros; rfl

noncomputable def reindexedPorts : Ports (reindexedQuotient Q d) (fun j => V (d.symm j)) where
  left e := (Equiv.sigmaCongrLeft (β := V) d.symm).symm
    (p.left ((quotientIso Q d).mapEdgeSet e))
  right e := (Equiv.sigmaCongrLeft (β := V) d.symm).symm
    (p.right ((quotientIso Q d).mapEdgeSet e))
  endpoints e := by
    apply Sym2.map.injective d.symm.injective
    have proj (x : Σ i,V i) :
        d.symm ((Equiv.sigmaCongrLeft (β := V) d.symm).symm x).fst=x.fst :=
      congrArg Sigma.fst ((Equiv.sigmaCongrLeft (β := V) d.symm).apply_symm_apply x)
    simp only [Sym2.map_mk,proj]
    exact p.endpoints ((quotientIso Q d).mapEdgeSet e)

noncomputable def reindexedTokens :
    Edge (reindexedQuotient Q d) (fun j => V (d.symm j)) (fun j => G (d.symm j)) ≃
      Edge Q V G :=
  (Equiv.sigmaCongrLeft (β := fun i => (G i).edgeSet) d.symm).sumCongr
    (quotientIso Q d).mapEdgeSet

 theorem reindexed_endpoints (e : Edge (reindexedQuotient Q d)
      (fun j => V (d.symm j)) (fun j => G (d.symm j))) :
    (endpoints (reindexedQuotient Q d) _ _ (reindexedPorts Q d V p) e).map
      (Equiv.sigmaCongrLeft (β := V) d.symm) =
        endpoints Q V G p (reindexedTokens Q d V G e) := by
  cases e with
  | inl e =>
    rcases e with ⟨j,e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => rfl
  | inr e =>
    simp only [endpoints,reindexedPorts,Sym2.map_mk,Equiv.apply_symm_apply]
    rfl

/-- All original packet vertices, internal edges and bridges survive physical
reindexing, not just their counts or abstract tree shape. -/
noncomputable def reindexedGraphIso :
    graph (reindexedQuotient Q d) (fun j => V (d.symm j)) (fun j => G (d.symm j))
      (reindexedPorts Q d V p) ≃g graph Q V G p where
  toEquiv := Equiv.sigmaCongrLeft (β := V) d.symm
  map_rel_iff' := by
    intro x y
    let eV := Equiv.sigmaCongrLeft (β := V) d.symm
    constructor
    · intro hxy
      change s(eV x,eV y) ∈ (graph Q V G p).edgeSet at hxy
      rw [graph_edgeSet] at hxy
      obtain ⟨e,he⟩ := hxy
      let t := (reindexedTokens Q d V G).symm e
      have ht : endpoints (reindexedQuotient Q d) _ _ (reindexedPorts Q d V p) t=s(x,y) := by
        apply Sym2.map.injective eV.injective
        rw [reindexed_endpoints]
        simpa [t] using he
      change s(x,y) ∈ (graph (reindexedQuotient Q d) _ _ (reindexedPorts Q d V p)).edgeSet
      rw [graph_edgeSet]
      exact ⟨t,ht⟩
    · intro hxy
      change s(x,y) ∈ (graph (reindexedQuotient Q d) _ _ (reindexedPorts Q d V p)).edgeSet at hxy
      rw [graph_edgeSet] at hxy
      obtain ⟨e,he⟩ := hxy
      change s(eV x,eV y) ∈ (graph Q V G p).edgeSet
      rw [graph_edgeSet]
      refine ⟨reindexedTokens Q d V G e,?_⟩
      rw [← reindexed_endpoints,he]
      rfl

/-- Pulling a quotient labeling to its physical depth makes that depth literal. -/
 theorem reindexed_depth {h : ℕ} (g : GracefulLabeling Q h) (i : Fin (h+1)) :
    depth (g.pullback (quotientIso Q (depth g))) i=i := by
  change foldedDepthEquiv h (g.label ((depth g).symm i))=i
  exact (depth g).apply_symm_apply i

end ExactPath.QuotientPacket
