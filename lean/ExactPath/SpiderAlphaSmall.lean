import ExactPath.SpiderAmalgamationLabeling
import ExactPath.SpiderAmalgamationAdj
import ExactPath.SpiderEvenTripleLarge
import ExactPath.SpiderCanonical

/-! # Alpha amalgamation and balanced small-spider constructions

The established literal amalgamation bijections also preserve an alpha cut
when both inputs are alpha. This supplies small spiders by joining two paths
at their prescribed zero vertices; no external existence theorem is assumed.
-/
namespace ExactPath.SpiderAmalgamation
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  {n m : ℕ}

/-- The actual amalgamation is alpha when both its input labelings are alpha. -/
noncomputable def alphaLabeling (g : AlphaLabeling G n) (f : AlphaLabeling H m)
    (r : V) (w : W) (hw : (f.label w).val=0) (hc : 0<g.cut)
    (hr : (g.label r).val=g.cut-1) (hf : 0<f.cut) : AlphaLabeling (graph G H r w) (n+m) where
  toGracefulLabeling := labeling g f.toGracefulLabeling r w hw hc hr
  cut := g.cut+f.cut-1
  cut_le := by have := g.cut_le; have := f.cut_le; omega
  cross x y h := by
    change (rawRank g f.toGracefulLabeling w x<g.cut+f.cut-1 ∧
        g.cut+f.cut-1≤rawRank g f.toGracefulLabeling w y) ∨
      (rawRank g f.toGracefulLabeling w y<g.cut+f.cut-1 ∧
        g.cut+f.cut-1≤rawRank g f.toGracefulLabeling w x)
    rcases (adj_iff G H r w x y).mp h with
      ⟨a,b,hab,rfl,rfl⟩ | ⟨a,b,hab,rfl,rfl⟩
    · have hga := (g.label a).isLt
      have hgb := (g.label b).isLt
      have hfc := f.cut_le
      simp only [rawRank]
      rcases g.cross hab with hh | hh
      · rw [if_pos hh.1,if_neg (not_lt.mpr hh.2)]; left; omega
      · rw [if_neg (not_lt.mpr hh.2),if_pos hh.1]; right; omega
    · rw [rawRank_right g f.toGracefulLabeling r w hw hc hr,
        rawRank_right g f.toGracefulLabeling r w hw hc hr]
      rcases f.cross hab with hh | hh
      · left; omega
      · right; omega

/-- Zero/zero path amalgamation retains the alpha property. -/
noncomputable def zeroAlphaLabeling (g : AlphaLabeling G n) (f : AlphaLabeling H m)
    (r : V) (w : W) (hg : (g.label r).val=0) (hf : (f.label w).val=0)
    (hc : 0<g.cut) (hfc : 0<f.cut) : AlphaLabeling (graph G H r w) (n+m) :=
  alphaLabeling g.invertBands f r w hf hc (by simp [hg,hc]) hfc

@[simp] theorem alphaLabeling_cut (g : AlphaLabeling G n) (f : AlphaLabeling H m)
    (r : V) (w : W) (hw : (f.label w).val=0) (hc : 0<g.cut)
    (hr : (g.label r).val=g.cut-1) (hf : 0<f.cut) :
    (alphaLabeling g f r w hw hc hr hf).cut=g.cut+f.cut-1 := rfl

@[simp] theorem zeroAlphaLabeling_cut (g : AlphaLabeling G n) (f : AlphaLabeling H m)
    (r : V) (w : W) (hg : (g.label r).val=0) (hf : (f.label w).val=0)
    (hc : 0<g.cut) (hfc : 0<f.cut) :
    (zeroAlphaLabeling g f r w hg hf hc hfc).cut=g.cut+f.cut-1 := rfl

 theorem zeroAlphaLabeling_hub (g : AlphaLabeling G n) (f : AlphaLabeling H m)
    (r : V) (w : W) (hg : (g.label r).val=0) (hf : (f.label w).val=0)
    (hc : 0<g.cut) (hfc : 0<f.cut) :
    ((zeroAlphaLabeling g f r w hg hf hc hfc).label (.inl r)).val=g.cut-1 :=
  zeroLabeling_hub g f.toGracefulLabeling r w hg hf hc

end ExactPath.SpiderAmalgamation

namespace ExactPath.SpiderAlphaSmall

/-- The literal canonical packet graph is a tree for every positive arm packet. -/
theorem canonical_isTree {h : ℕ} (n : Fin (h+1) → ℕ) (hp : ∀ i,0<n i) :
    (SpiderCanonical.graph n hp).IsTree := by
  apply packetGraph_isTree
  intro i
  exact pathGraph_isTree _ (hp i)

/-- Two marked paths, whose amalgamation has leg lengths
`2*a-1, 2*b, 2*c, 2*d`. -/
noncomputable def fourGraph (a b c d : ℕ) (ha : 0<a) :=
  SpiderAmalgamation.graph
    (SimpleGraph.pathGraph (2*(a+b))) (SimpleGraph.pathGraph (2*(c+d)+1))
    (⟨2*a-1,by omega⟩ : Fin (2*(a+b)))
    (⟨2*c,by omega⟩ : Fin (2*(c+d)+1))

/-- All the needed balanced four-leg spiders, without an ordering hypothesis. -/
theorem four_alpha (a b c d : ℕ) (ha : 0<a) (hc : 2≤c) (hd : 2≤d) :
    ∃ f : AlphaLabeling (fourGraph a b c d ha) (2*(a+b+c+d)-1),
      f.cut=a+b+c+d := by
  obtain ⟨g,hg,hg0⟩ := PathZero.even (a+b) ⟨2*a-1,by omega⟩
  obtain ⟨f,hf,hf0⟩ := PathZero.even_arms c d hc hd
  have h : ∃ F : AlphaLabeling (fourGraph a b c d ha)
      ((2*(a+b)-1)+2*(c+d)), F.cut=a+b+c+d := by
    refine ⟨SpiderAmalgamation.zeroAlphaLabeling g f _ _ hg0 hf0
      (by omega) (by omega),?_⟩
    change g.cut+f.cut-1=a+b+c+d
    omega
  rwa [show (2*(a+b)-1)+2*(c+d)=2*(a+b+c+d)-1 by omega] at h

end ExactPath.SpiderAlphaSmall
