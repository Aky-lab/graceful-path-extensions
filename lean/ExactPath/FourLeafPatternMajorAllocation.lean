import ExactPath.FourLeafPatternSeedData
import ExactPath.FourLeafPatternDepthAllocation
import ExactPath.FourLeafPatternQuotient
import ExactPath.DecoratedSparseAllocation

/-! # Actual major-tree labeling and allocation on one fixed quotient -/
noncomputable section
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern
  DecoratedContraction Filter Asymptotics
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)]
  (P : Cut G D.majorCut) (central : P.Major) (hc : P.encoding.parent central.val=P.root)

def namedActualTotal (t : ℕ) (j : Fin (Fintype.card P.Major)) : ℕ :=
  actualGroupTotal G S D P central t (DecoratedSparse.groupIndex.symm j)

/-- The fixed quotient and all its actual eventual corrected allocations.
Every field is constructed by `exists_actualAllocation` below. -/
structure ActualAllocation (q : Component G D.majorCut → ℕ) (B : ℕ) where
  counts : P.Major → ℕ
  minimum : ∀ e,6≤counts e
  even : ∀ e,counts e%2=0
  size : ℕ
  labeling : AlphaLabeling ((layout P.encoding (fun _ => 0) central hc).quotient counts) size
  midpoint : 2*labeling.cut=size+1
  corrected : ∀ᶠ t in atTop,∃ H : ℕ,∃ p : Fin (size+1) → ℕ,
    ∃ delta : Fin (Fintype.card P.Major) → ℤ,
      Nonempty (CorrectedComparableBaseline
        (DecoratedSparse.allocationName P.encoding (fun _ => 0) central hc counts labeling.toGracefulLabeling)
        H p (namedActualTotal G S D P central t) delta) ∧
      (∀ j,p j≤1) ∧
      (∀ i,(preparedOrder G S D q t i+1)%2=
        p (QuotientPacket.depth labeling.toGracefulLabeling
          (seedPiece central counts (fun e => by have := minimum e; omega) i))%2) ∧
      100*((((size+1:ℕ):ℝ))+1)^2*((preparedBound G S D B t:ℝ)+1)+
        200*((Fintype.card P.Major:ℝ)+1)^2*(∑ g,|(delta g:ℝ)|)≤(H/(size+1):ℕ)

set_option maxHeartbeats 1200000 in
theorem exists_actualAllocation (hG : G.IsTree)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4)
    (q : Component G D.majorCut → ℕ) (B : ℕ) :
    Nonempty (ActualAllocation G S D P central hc q B) := by
  classical
  let index : P.Major ≃ Fin (Fintype.card P.Major) := DecoratedSparse.groupIndex
  let total := namedActualTotal G S D P central
  let major : ℕ → ℝ := fun t => ((∑ e,D.counts t e:ℕ):ℝ)
  let v := fun j => majorLimit G S D P (index.symm j)
  have hmajor : Tendsto major atTop atTop :=
    tendsto_natCast_atTop_atTop.comp D.total_diverges
  have hlim : ∀ j,Tendsto (fun t => (total t j:ℝ)/major t) atTop (nhds (v j)) :=
    fun j => actualGroupTotal_ratio G S hG D P central (index.symm j)
  obtain ⟨k,hk,heven,X,E,hX,hC,hE,hall⟩ := exists_scale_for_every_name total major
    (preparedBound G S D B) v (fun j => majorLimit_pos G S D P (index.symm j))
    hmajor hlim (preparedBound_sublinear G S D B)
  let counts := fun e => k (index e)
  have hmin : ∀ e,6≤counts e := fun e => hk (index e)
  have hev : ∀ e,counts e%2=0 := fun e => heven (index e)
  obtain ⟨h,g,hmid,_⟩ := rooted_layout_balanced_alpha P.encoding (fun _ => 0) central hc
    (majorTree_four_leaves G S hG D hpattern) counts hmin hev
  let d := QuotientPacket.depth g.toGracefulLabeling
  have hcount : ∀ j,(∑ z,if ComparableContraction.depthName index counts d z=j then (1:ℕ) else 0)=k j := by
    intro j
    rw [ComparableContraction.depth_name_counts]
    exact congrArg k (index.apply_symm_apply j)
  have herr := hall (h+1) (ComparableContraction.depthName index counts d) hcount
  refine ⟨⟨counts,hmin,hev,h,g,hmid,?_⟩⟩
  exact eventually_depth_corrected index central counts (fun e => by have := hmin e; omega) d
    (fun t i => preparedOrder G S D q t i+1) total X (preparedBound G S D B) E hX hC hE herr

end ExactPath.FourLeafPattern
