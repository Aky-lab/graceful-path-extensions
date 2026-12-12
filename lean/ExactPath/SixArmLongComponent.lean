import ExactPath.SpiderLongArm

/-! # The alpha half of the long-largest-leg six-arm construction

The literal graph consists of a path of order `2*(u+v)` with internal mark
`2*u-1`, and a new arm of `2*w` edges. Its leg lengths at that mark are
`2*u-1, 2*v, 2*w`. This file constructs its alpha labeling and preserves
zero at the hub whenever `u+v≤w`. It does not assert the remaining three-arm
centered-zero theorem or the completed six-arm theorem.
-/
namespace ExactPath.SixArm

def longComponent (u v w : ℕ) (hu : 0<u) (hv : 0<v) (hw : 0<w) :=
  bridgeGraph (SimpleGraph.pathGraph (2*w)) (SimpleGraph.pathGraph (2*(u+v)))
    (pathFirst (by omega)) (⟨2*u-1,by omega⟩ : Fin (2*(u+v)))

def longHub (u v w : ℕ) (hu : 0<u) (hv : 0<v) :
    Fin (2*w) ⊕ Fin (2*(u+v)) := .inr ⟨2*u-1,by omega⟩

/-- Self-contained alpha construction for the three legs used on the alpha
side of the long-leg six-arm proof. -/
theorem longComponent_alpha_zero (u v w : ℕ) (hu : 0<u) (hv : 0<v)
    (hlarge : u+v≤w) :
    ∃ f : AlphaLabeling (longComponent u v w hu hv (by omega))
      (2*w-1+(2*(u+v)-1)+1),
      f.cut=u+v+w ∧ (f.label (longHub u v w hu hv)).val=0 := by
  obtain ⟨g,hcut,hzero⟩ := PathZero.even (u+v) ⟨2*u-1,by omega⟩
  have hc : 0<g.cut := by omega
  have hk : g.cut≤w := by omega
  obtain ⟨f,hf,hz⟩ := SpiderLongArm.exists_even_attachment g _ hzero hc w hk
  exact ⟨f,by omega,hz⟩

/-- The underlying three-arm graph is a tree independently of its numbering. -/
theorem longComponent_isTree (u v w : ℕ) (hu : 0<u) (hv : 0<v) (hw : 0<w) :
    (longComponent u v w hu hv hw).IsTree := by
  apply bridgeGraph_isTree_finite
  · exact pathGraph_isTree _ (by omega)
  · exact pathGraph_isTree _ (by omega)

end ExactPath.SixArm
