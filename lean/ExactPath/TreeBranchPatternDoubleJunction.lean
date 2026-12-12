import ExactPath.TreeBranchPatternConnector
import ExactPath.TreeBranchPatternShapes
import ExactPath.TreeBranchPatternStarCanonical

/-! # Actual two-junction trees as exact connectors of marked paths -/
namespace ExactPath.TreeBranchPattern

/-- Change the two endpoint cores while preserving the actual marks and exact
number of internal connector vertices. -/
def connectorPullbackIso {A B C D : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    {G' : SimpleGraph C} {H' : SimpleGraph D} (e : G ≃g G') (f : H ≃g H')
    (r : C) (s : D) (k : ℕ) :
    connectorGraph G H (e.symm r) (f.symm s) k ≃g connectorGraph G' H' r s k where
  toEquiv := Equiv.sumCongr (Equiv.sumCongr e.toEquiv f.toEquiv) (Equiv.refl _)
  map_rel_iff' := by
    have he (x : A) : e x = r ↔ x = e.symm r := by
      constructor
      · intro h; simpa using congrArg e.symm h
      · intro h; simpa using congrArg e h
    have hf (x : B) : f x = s ↔ x = f.symm s := by
      constructor
      · intro h; simpa using congrArg f.symm h
      · intro h; simpa using congrArg f h
    intro x y
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      simp [connectorGraph,e.map_adj_iff,f.map_adj_iff,he,hf]

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open ComponentQuotient

/-- Two actual degree-three junctions, with no other junctions, give two marked
ordinary paths joined by an exact connector. Both original junction vertices
are preserved explicitly by the resulting graph isomorphism. -/
theorem exists_double_junction_path_iso (hG : G.IsTree) (a b : V) (hab : a ≠ b)
    (ha : G.degree a ≤ 3) (hb : G.degree b ≤ 3)
    (hdeg : ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2) :
    ∃ (m n k : ℕ) (r : Fin m) (s : Fin n)
      (E : connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s k ≃g G),
      0 < m ∧ 0 < n ∧ E (.inl (.inl r)) = a ∧ E (.inl (.inr s)) = b := by
  classical
  obtain ⟨p,hp,_⟩ := hG.existsUnique_path a b
  obtain ⟨m,hm,⟨L⟩⟩ := first_spine_component_path G hG p hp hab ha hdeg
  obtain ⟨n,hn,⟨R⟩⟩ := last_spine_component_path G hG p hp hab hb hdeg
  let a' : SpineLeft G p := ⟨a,rfl⟩
  let b' : SpineRight G p := ⟨b,rfl⟩
  let C := connectorPullbackIso L R a' b' (p.length-1)
  let E := C.trans (spineConnectorIso G hG p hp hab (fun v _ hva hvb => hdeg v hva hvb))
  refine ⟨m,n,p.length-1,L.symm a',R.symm b',E,hm,hn,?_,?_⟩
  · change (L (L.symm a')).val = a
    simp [a']
  · change (R (R.symm b')).val = b
    simp [b']

/-- A complete four-leaf structural bridge to explicit existing graph models.
No abstract shape provider appears in the hypotheses. -/
theorem four_leaf_graph_classification (hG : G.IsTree) (hL : Nat.card (Leaves G) ≤ 4) :
    (∃ n : ℕ, 0 < n ∧ Nonempty (SimpleGraph.pathGraph n ≃g G)) ∨
    (∃ (k : ℕ), (k = 2 ∨ k = 3) ∧
      ∃ (n : Fin (k+1) → ℕ) (hn : ∀ i, 0 < n i),
        Nonempty (SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn) ≃g G)) ∨
    (∃ (m n k : ℕ) (r : Fin m) (s : Fin n),
      Nonempty (connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s k ≃g G)) := by
  classical
  rcases four_leaf_path_or_junctions G hG hL with hp | ⟨c,hc,hd⟩ | ⟨a,b,hab,ha,hb,hd⟩
  · exact Or.inl hp
  · right; left
    rcases hc with hc | hc
    · refine ⟨2,Or.inl rfl,?_⟩
      exact exists_canonical_single_junction_iso G c hG hd 2 hc
    · refine ⟨3,Or.inr rfl,?_⟩
      exact exists_canonical_single_junction_iso G c hG hd 3 hc
  · right; right
    obtain ⟨m,n,k,r,s,E,_⟩ := exists_double_junction_path_iso G hG a b hab (by omega) (by omega) hd
    exact ⟨m,n,k,r,s,⟨E⟩⟩

end ExactPath.TreeBranchPattern
