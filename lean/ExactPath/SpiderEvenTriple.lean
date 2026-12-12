import ExactPath.SpiderLongArm
import ExactPath.PathZeroOddOffCenter

/-! # Centered graceful three-even-arm spiders with unequal shorter arms

This is an explicit, limited parity subfamily, not the general centered
three-leg theorem. The shorter arms must be unequal; all three are even.
-/
namespace ExactPath.SpiderEvenTriple

/-- Every ordinary endpoint rank is available for an even path, although
its low/high orientation may depend on the requested rank. -/
theorem even_endpoint (k d : ℕ) (hd : d<2*k) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph (2*k)) (2*k-1),
      (f.label (pathFirst (by omega))).val=d := by
  by_cases h : d<k
  · obtain ⟨f,_,hf,_⟩ := exists_even_alpha_labeling_path k d h
    exact ⟨f,hf⟩
  · obtain ⟨f,_,hf,_⟩ := exists_even_alpha_labeling_path k (2*k-1-d) (by omega)
    refine ⟨f.complement,?_⟩
    change (Fin.revPerm (f.label _)).val=d
    rw [rev_value,hf]; omega

/-- The weaker graceful attachment bound uses all endpoint ranks, rather
than only the high endpoint ranks required to preserve alpha. -/
theorem even_attachment {W : Type*} {H : SimpleGraph W} {m : ℕ}
    (g : AlphaLabeling H m) (w : W) (hw : (g.label w).val=0)
    (hc : 0<g.cut) (k : ℕ) (hk : g.cut≤2*k) :
    ∃ f : GracefulLabeling
      (bridgeGraph (SimpleGraph.pathGraph (2*k)) H
        (pathFirst (by omega)) w) (2*k-1+m+1),
      (f.label (.inr w)).val=0 := by
  obtain ⟨f,hf⟩ := even_endpoint k (2*k-g.cut) (by omega)
  have hr : g.cut+(f.label (pathFirst (by omega))).val=2*k-1+1 := by
    rw [hf]; omega
  refine ⟨SpiderLongArm.lowZeroGracefulJoin f.toGracefulLabeling g _ w hw hc hr,?_⟩
  change (blockLabel f.toGracefulLabeling g (.inr w)).val=0
  simp [hw,hc]

/-- Literal spider with arm lengths `2*u, 2*v, 2*w`: the first two arms
are a path with junction `2*u`, and the third is bridged onto that junction. -/
def graph (u v w : ℕ) (hw : 0<w) :=
  bridgeGraph (SimpleGraph.pathGraph (2*w)) (SimpleGraph.pathGraph (2*(u+v)+1))
    (pathFirst (by omega)) (⟨2*u,by omega⟩ : Fin (2*(u+v)+1))

def hub (u v w : ℕ) : Fin (2*w) ⊕ Fin (2*(u+v)+1) :=
  .inr ⟨2*u,by omega⟩

/-- A centered graceful construction for unequal two shorter even arms.
No provider for a path or spider labeling occurs among the hypotheses. -/
theorem graceful_zero (u v w : ℕ) (hu : 0<u) (huv : u<v) (hvw : v≤w) :
    ∃ f : GracefulLabeling (graph u v w (by omega))
      (2*w-1+2*(u+v)+1), (f.label (hub u v w)).val=0 := by
  obtain ⟨g,hcut,hzero⟩ := PathZero.odd_unequal_even_arms u v (by omega)
  exact even_attachment g _ hzero (by omega) w (by omega)

theorem isTree (u v w : ℕ) (hw : 0<w) : (graph u v w hw).IsTree := by
  apply bridgeGraph_isTree
  · exact pathGraph_isTree _ (by omega)
  · exact pathGraph_isTree _ (by omega)

end ExactPath.SpiderEvenTriple
