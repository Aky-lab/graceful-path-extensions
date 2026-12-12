import ExactPath.ValleyPatternAdmissibility

/-! # Source restrictions depend only on their actual selected edge lengths -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentAbsorption
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

 theorem LeafSpine.admissible_congr (P : LeafSpine G) (hG : G.IsTree)
    (a b : Sym2 V → ℝ) (heq : ∀ x y, G.Adj x y → a s(x,y)=b s(x,y))
    (ha : P.Admissible G hG a) : P.Admissible G hG b := by
  constructor
  · intro v y hy
    rw [← heq v.val (P.toSpine.attachment G v) (P.toSpine.attachment_adj G v),
      ← heq _ y hy]
    exact ha.1 v y hy
  · have hm : (P.armList G hG).map (fun v => b s(v.val,P.toSpine.attachment G v)) =
        (P.armList G hG).map (fun v => a s(v.val,P.toSpine.attachment G v)) := by
      apply List.map_congr_left
      intro v hv
      exact (heq _ _ (P.toSpine.attachment_adj G v)).symm
    rw [hm]
    exact ha.2

 theorem patternWeight_congr (S : Set G.edgeSet) (hG : G.IsTree)
    (a b : G.edgeSet → ℕ) (heq : ∀ e ∈ S,a e=b e) :
    patternWeight G S hG a = patternWeight G S hG b := by
  classical
  funext e
  unfold patternWeight quotientRawWeight
  split_ifs with h
  · unfold quotientWeight
    let f := (selectedEdgeEquiv G (originalCut G S) hG.isAcyclic (originalCut_subset G S)).symm ⟨e,h⟩
    obtain ⟨g,hg,hgf⟩ := f.property
    change physicalWeight G a f.val = physicalWeight G b f.val
    rw [← hgf,physicalWeight_edge,physicalWeight_edge,heq g hg]
  · rfl

 theorem CountsAdmissible.congr (S : Set G.edgeSet) (hG : G.IsTree)
    (P : HostPattern G S) (a b : G.edgeSet → ℕ) (heq : ∀ e ∈ S,a e=b e)
    (ha : CountsAdmissible G S hG P a) : CountsAdmissible G S hG P b := by
  unfold CountsAdmissible at *
  rw [← patternWeight_congr G S hG a b heq]
  exact ha

end ExactPath.ValleyPattern
