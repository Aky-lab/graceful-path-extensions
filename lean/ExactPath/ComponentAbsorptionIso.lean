import ExactPath.ComponentAbsorptionEndpoints
import ExactPath.ComponentSubdivisionOrientation

/-! # Exact absorption of disjoint fixed subdivision coordinates -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (b n : G.edgeSet → ℕ) (hG : G.IsTree) (hd : ∀ e,b e=0 ∨ n e=0)

 theorem endpoints_map (t : Token (Host G O b) (freshCount G O b n hG)) :
    (tokenEdge (Host G O b) (hostOrientation G O b hG) (freshCount G O b n hG) t).val.map
      (vertexEquiv G O b n hG hd) =
    (tokenEdge G O (fun e => b e+n e) (tokenEquiv G O b n hG hd t)).val := by
  rcases t with ⟨f,j⟩
  simp only [tokenEdge,Sym2.map_mk,left_endpoint,right_endpoint]

/-- Fixed subdivisions become an actual new host. Subdivision at the remaining
original sites gives exactly the original full requested graph, with all old
vertex and source-segment identities retained. -/
noncomputable def disjointIso :
    graph (Host G O b) (hostOrientation G O b hG) (freshCount G O b n hG) ≃g
      graph G O (fun e => b e+n e) where
  toEquiv := vertexEquiv G O b n hG hd
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      obtain ⟨t,ht⟩ := tokenEdge_surjective G O (fun e => b e+n e)
        ⟨s(vertexEquiv G O b n hG hd x,vertexEquiv G O b n hG hd y),h⟩
      obtain ⟨t,rfl⟩ := (tokenEquiv G O b n hG hd).surjective t
      have he : (tokenEdge (Host G O b) (hostOrientation G O b hG)
          (freshCount G O b n hG) t).val = s(x,y) := by
        apply Sym2.map.injective (vertexEquiv G O b n hG hd).injective
        rw [endpoints_map]
        exact congrArg Subtype.val ht
      change s(x,y) ∈ (graph (Host G O b) (hostOrientation G O b hG)
        (freshCount G O b n hG)).edgeSet
      rw [← he]
      exact (tokenEdge _ _ _ t).property
    · intro h
      obtain ⟨t,ht⟩ := tokenEdge_surjective (Host G O b) (hostOrientation G O b hG)
        (freshCount G O b n hG) ⟨s(x,y),h⟩
      have he := congrArg (fun e => e.val.map (vertexEquiv G O b n hG hd)) ht
      dsimp only at he
      rw [endpoints_map] at he
      change s(vertexEquiv G O b n hG hd x,vertexEquiv G O b n hG hd y) ∈
        (graph G O (fun e => b e+n e)).edgeSet
      simp only [Sym2.map_mk] at he
      rw [← he]
      exact (tokenEdge _ _ _ (tokenEquiv G O b n hG hd t)).property

@[simp] theorem disjointIso_original (v : V) :
    disjointIso G O b n hG hd (.inl (.inl v))=.inl v := rfl

 theorem disjointIso_edge (t : Token (Host G O b) (freshCount G O b n hG)) :
    (disjointIso G O b n hG hd).mapEdgeSet
      (tokenEdge (Host G O b) (hostOrientation G O b hG) (freshCount G O b n hG) t) =
    tokenEdge G O (fun e => b e+n e) (tokenEquiv G O b n hG hd t) := by
  apply Subtype.ext
  exact endpoints_map G O b n hG hd t

/-- A canonical orientation on the absorbed host requires only explicit
coordinate reversals; it is not an additional representation assumption. -/
noncomputable def canonicalDisjointIso :
    graph (Host G O b) (canonicalOrientation (Host G O b)) (freshCount G O b n hG) ≃g
      graph G O (fun e => b e+n e) :=
  (orientationIso (Host G O b) (canonicalOrientation _) (hostOrientation G O b hG)
    (freshCount G O b n hG)).trans (disjointIso G O b n hG hd)

@[simp] theorem canonicalDisjointIso_original (v : V) :
    canonicalDisjointIso G O b n hG hd (.inl (.inl v))=.inl v := rfl

end ExactPath.ComponentAbsorption
