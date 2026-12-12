import ExactPath.OrderedAsymptoticCut
import ExactPath.OrderedAsymptoticScale
import ExactPath.OrderedPatternLayout

/-! # Ordered balanced labels and exact sparse allocation on one major quotient -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption FourLeafPattern
  DecoratedContraction Filter Asymptotics
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree)
  [Fintype (quotient G (originalCut G S)).edgeSet]
  (D : Data (quotient G (originalCut G S))) (eta : ℝ)
  (N : NormalizedBad G S) [Fintype (Component G N.majorCut)]
  (E : RootedEdgeEncoding (quotient G N.majorCut) (majorData G S hG D N).root)
  (central : (orderedCut G S hG D N E).Major)
  (hmin : ∀e,(majorData G S hG D N).rank (E.edge central)≤(majorData G S hG D N).rank (E.edge e))
  (hc : E.parent central.val=(majorData G S hG D N).root)

include hmin in
/-- The actual ordered induction builds the labeling, matching even counts,
and corrected allocation together. There is no balanced-quotient provider. -/
theorem exists_ordered_actualAllocation (heta : 0<eta)
    (hord : OrderedBad G S hG D N eta)
    (q : Component G N.majorCut → ℕ) (B : ℕ) :
    Nonempty (ActualAllocation G S N (orderedCut G S hG D N E) central hc q B) := by
  classical
  let P := orderedCut G S hG D N E
  let M := majorData G S hG D N
  let index : P.Major ≃ Fin (Fintype.card P.Major) := DecoratedSparse.groupIndex
  let edgeIndex : (quotient G N.majorCut).edgeSet ≃ Fin (Fintype.card P.Major) :=
    E.edgeEquiv.symm.trans index
  let total := namedActualTotal G S N P central
  let major : ℕ → ℝ := fun t => ((∑e,N.counts t e:ℕ):ℝ)
  let v := fun j => majorLimit G S N P (index.symm j)
  let earlier := fun j => (M.earlier (E.edge (index.symm j))).image edgeIndex
  have hv_id (f : (quotient G N.majorCut).edgeSet) :
      v (edgeIndex f)=patternValue G hG N.majorCut N.majorCut_subset_edges N.limit f := by
    dsimp only [v,edgeIndex,Equiv.trans_apply]
    have hh := congrArg (majorLimit G S N P) (index.symm_apply_apply (E.edgeEquiv.symm f))
    apply hh.trans
    rw [orderedCut_majorLimit]
    change patternValue G hG N.majorCut N.majorCut_subset_edges N.limit
      (E.edgeEquiv (E.edgeEquiv.symm f))=_
    rw [E.edgeEquiv.apply_symm_apply]
  have hgap : ∀j,∑f∈earlier j,v f<v j := by
    intro j
    dsimp only [earlier]
    rw [Finset.sum_image (fun a _ b _ h => edgeIndex.injective h)]
    simp_rw [hv_id]
    exact major_limit_strict G S hG D N eta heta hord (E.edge (index.symm j))
  have hmajor : Tendsto major atTop atTop := tendsto_natCast_atTop_atTop.comp N.total_diverges
  have hlim : ∀j,Tendsto (fun t => (total t j:ℝ)/major t) atTop (nhds (v j)) :=
    fun j => actualGroupTotal_ratio G S hG N P central (index.symm j)
  obtain ⟨k,hk,heven,hhalf,X,R,hX,hC,hR,hall⟩ := exists_ordered_scale_for_every_name total major
    (preparedBound G S N B) v (fun j => majorLimit_pos G S N P (index.symm j)) earlier hgap
    hmajor hlim (preparedBound_sublinear G S N B)
  let counts := fun e => k (index e)
  have hcounts : ∀e,6≤counts e := fun e => by
    change 6≤k (index e)
    have := hk (index e)
    omega
  have hev : ∀e,counts e%2=0 := fun e => heven (index e)
  have hmargin : ∀e,∑f∈M.earlier (E.edge e),counts (E.edgeEquiv.symm f)/2<counts e/2 := by
    intro e
    have hh := hhalf (index e)
    dsimp only [earlier] at hh
    rw [index.symm_apply_apply,Finset.sum_image (fun a _ b _ h => edgeIndex.injective h)] at hh
    exact hh
  obtain ⟨h,g,hmid⟩ := M.layout_balanced E central hmin counts
    (fun e => by have := hcounts e; omega) (fun e => Nat.even_iff.mpr (hev e)) hmargin
  let depth := QuotientPacket.depth g.toGracefulLabeling
  have hcount : ∀j,(∑z,if ComparableContraction.depthName index counts depth z=j then (1:ℕ) else 0)=k j := by
    intro j
    rw [ComparableContraction.depth_name_counts]
    exact congrArg k (index.apply_symm_apply j)
  have herr := hall (h+1) (ComparableContraction.depthName index counts depth) hcount
  refine ⟨⟨counts,hcounts,hev,h,g,hmid,?_⟩⟩
  exact eventually_depth_corrected index central counts (fun e => by have := hcounts e; omega) depth
    (fun t i => preparedOrder G S N q t i+1) total X (preparedBound G S N B) R hX hC hR herr

end ExactPath.OrderedPattern
