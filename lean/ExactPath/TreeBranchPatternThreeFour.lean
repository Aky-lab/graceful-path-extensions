import ExactPath.TreeBranchPatternDoubleJunction
import ExactPath.TreeBranchPatternSpineDegree

/-! # The actual degree-three/degree-four two-junction shape -/
namespace ExactPath.TreeBranchPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open ComponentQuotient

/-- A degree-three/degree-four tree is an exact connector of a marked path and
an actual three-arm spider. The latter hub is the original degree-four junction,
whose fourth incident direction is the connector. -/
theorem exists_three_four_junction_iso (hG : G.IsTree) (a b : V) (hab : a ≠ b)
    (ha : G.degree a = 3) (hb : G.degree b = 4)
    (hdeg : ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2) :
    ∃ (m k : ℕ) (r : Fin m) (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i),
      Nonempty (connectorGraph (SimpleGraph.pathGraph m)
        (SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn))
        r (SpiderCanonical.hub (canonicalArmOrders n) (canonicalArmOrders_pos n hn)) k ≃g G) := by
  classical
  obtain ⟨p,hp,_⟩ := hG.existsUnique_path a b
  obtain ⟨m,hm,⟨L⟩⟩ := first_spine_component_path G hG p hp hab (by omega) hdeg
  let F := subtreeEdges G (spineSet G p)
  let d := componentOf G F b
  let B := componentGraph G F d
  let b' : Fiber G F d := ⟨b,rfl⟩
  have ht : B.IsTree := componentGraph_isTree G F hG.isAcyclic d
  have hd : ∀ v, v ≠ b' → B.degree v ≤ 2 := by
    intro v hv
    exact last_spine_component_nonroot_degree G hG p hp hab hdeg v hv
  have hbd : B.degree b' = 3 := by
    have hh := last_spine_component_root_degree G hG p hp hab
    rw [hb] at hh
    change B.degree b' + 1 = 4 at hh
    omega
  obtain ⟨n,hn,R,hR⟩ := exists_canonical_single_junction_hub_iso B b' ht hd 2 hbd
  let a' : SpineLeft G p := ⟨a,rfl⟩
  have hmark : R.symm b' = SpiderCanonical.hub (canonicalArmOrders n) (canonicalArmOrders_pos n hn) := by
    apply R.injective
    simpa using hR.symm
  have E := (connectorPullbackIso L R a' b' (p.length-1)).trans
    (spineConnectorIso G hG p hp hab (fun v _ hva hvb => hdeg v hva hvb))
  rw [hmark] at E
  exact ⟨m,p.length-1,L.symm a',n,hn,⟨E⟩⟩

/-- Full graph-model classification for the five-leaf, at-most-six-edge base
patterns: a five-arm spider or the degree-three/degree-four connector shape. -/
theorem five_leaf_six_edge_graph_classification (hG : G.IsTree)
    (hL : Nat.card (Leaves G) = 5) (hE : G.edgeFinset.card ≤ 6) :
    (∃ (n : Fin 5 → ℕ) (hn : ∀ i, 0 < n i),
      Nonempty (SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn) ≃g G)) ∨
    (∃ (m k : ℕ) (r : Fin m) (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i),
      Nonempty (connectorGraph (SimpleGraph.pathGraph m)
        (SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn))
        r (SpiderCanonical.hub (canonicalArmOrders n) (canonicalArmOrders_pos n hn)) k ≃g G)) := by
  classical
  rcases five_leaf_six_edge_junctions G hG hL hE with ⟨c,hc,hd⟩ | ⟨a,b,hab,_,ha,hb,hd⟩
  · left
    exact exists_canonical_single_junction_iso G c hG hd 4 hc
  · right
    exact exists_three_four_junction_iso G hG a b hab ha hb
      (fun v hva hvb => by rw [hd v hva hvb]; omega)

end ExactPath.TreeBranchPattern
