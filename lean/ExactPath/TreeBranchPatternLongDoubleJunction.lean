import ExactPath.TreeBranchPatternLongSpider
import ExactPath.TreeBranchPatternMatchedConnector

/-! # Long double-junction normalization from actual tree data -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open ComponentQuotient

/-- The actual degree-three junctions become internal marks, and the metric
leaf bound becomes a bound on all four exact exterior coordinates. -/
theorem exists_long_double_junction_iso (hG : G.IsTree) {L : ℕ}
    (hL : LeafJunctionSeparated G L) (a b : V) (hab : a ≠ b)
    (ha : G.degree a=3) (hb : G.degree b=3)
    (hdeg : ∀ v, v ≠ a → v ≠ b → G.degree v≤2) :
    ∃ (m n k : ℕ) (r : Fin m) (s : Fin n)
      (E : connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s k ≃g G),
      L≤r.val ∧ L≤m-1-r.val ∧ L≤s.val ∧ L≤n-1-s.val := by
  classical
  obtain ⟨p,hp,_⟩ := hG.existsUnique_path a b
  obtain ⟨m,hm,⟨A⟩⟩ := first_spine_component_path G hG p hp hab (by omega) hdeg
  obtain ⟨n,hn,⟨B⟩⟩ := last_spine_component_path G hG p hp hab (by omega) hdeg
  let a' : SpineLeft G p := ⟨a,rfl⟩
  let b' : SpineRight G p := ⟨b,rfl⟩
  let r := A.symm a'
  let s := B.symm b'
  have hrdegree : (SimpleGraph.pathGraph m).degree r=2 := by
    have hc := first_spine_component_root_degree G hG p hp hab
    have hi := SimpleGraph.Iso.degree_eq A r
    have hAr : A r = a' := A.apply_symm_apply a'
    rw [ha] at hc
    simp only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hi hc ⊢
    rw [hAr] at hi
    dsimp only [a'] at hi
    rw [hi] at hc
    omega
  have hsdegree : (SimpleGraph.pathGraph n).degree s=2 := by
    have hc := last_spine_component_root_degree G hG p hp hab
    have hi := SimpleGraph.Iso.degree_eq B s
    have hBs : B s = b' := B.apply_symm_apply b'
    rw [hb] at hc
    simp only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hi hc ⊢
    rw [hBs] at hi
    dsimp only [b'] at hi
    rw [hi] at hc
    omega
  let E : connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s (p.length-1) ≃g G :=
    (connectorPullbackIso A B a' b' (p.length-1)).trans
    (spineConnectorIso G hG p hp hab (fun v _ hva hvb=>hdeg v hva hvb))
  have hEa : E (.inl (.inl r))=a := by change (A (A.symm a')).val=a; simp [a']
  have hEb : E (.inl (.inr s))=b := by change (B (B.symm b')).val=b; simp [b']
  have hsep : LeafJunctionSeparated
      (connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s (p.length-1)) L :=
    hL.pullback E
  have hda : 3≤(connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s (p.length-1)).degree (.inl (.inl r)) := by
    have hh := SimpleGraph.Iso.degree_eq E (.inl (.inl r))
    rw [hEa,ha] at hh
    omega
  have hdb : 3≤(connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s (p.length-1)).degree (.inl (.inr s)) := by
    have hh := SimpleGraph.Iso.degree_eq E (.inl (.inr s))
    rw [hEb,hb] at hh
    omega
  have hir := path_degree_two_internal r hrdegree
  have his := path_degree_two_internal s hsdegree
  have hleft := marked_path_exterior_bounds hsep (connectorLeftPathEmbedding m (Fin n) (p.length-1)) r
    (isMarkedPath_connector_left (SimpleGraph.pathGraph n) r s (p.length-1)) hir.1 hir.2 hda
  have hright := marked_path_exterior_bounds hsep (connectorRightPathEmbedding (Fin m) n (p.length-1)) s
    (isMarkedPath_connector_right (SimpleGraph.pathGraph m) r s (p.length-1)) his.1 his.2 hdb
  exact ⟨m,n,p.length-1,r,s,E,hleft.1,hleft.2,hright.1,hright.2⟩

end ExactPath.TreeBranchPattern
