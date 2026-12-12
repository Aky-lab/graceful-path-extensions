import ExactPath.OrderedAsymptoticMargins
import ExactPath.OrderedPatternCoarsenMargins
import ExactPath.FourLeafPatternExtraction

/-! # Ordered limiting proportions on the actual arbitrary-host major quotient -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentAbsorption Filter Topology
open scoped BigOperators
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree)

/-- A pattern edge retains its actual original host edge value. -/
noncomputable def patternValue (F : Set (Sym2 V)) (hF : F ⊆ G.edgeSet)
    (v : G.edgeSet → ℝ) (e : (quotient G F).edgeSet) : ℝ :=
  v (Data.retainedEdge F hG.isAcyclic hF e)

 theorem coarsened_patternValue (F K : Set (Sym2 V)) (hFK : F ⊆ K)
    (hK : K ⊆ G.edgeSet) (v : G.edgeSet → ℝ) :
    Data.coarsenedLength G F K hFK hG hK (patternValue G hG K hK v) =
      patternValue G hG F (hFK.trans hK) v := by
  funext e
  simp only [Data.coarsenedLength,patternValue,Data.retainedEdge,Equiv.symm_apply_apply]

variable [Fintype (quotient G (originalCut G S)).edgeSet]
  (O : Data (quotient G (originalCut G S))) (N : FourLeafPattern.NormalizedBad G S)

/-- Admissibility refers to the user's actual positive replacement lengths.
The bad sequence still consists of the exact full-host subdivision counts. -/
def OrderedBad (eta : ℝ) : Prop :=
  ∀n,O.RelativeMargin eta (patternValue G hG (originalCut G S) (originalCut_subset G S)
    (fun e => ((N.counts n e+1:ℕ):ℝ)))

 theorem pattern_limit_relativeMargin (eta : ℝ) (hord : OrderedBad G S hG O N eta) :
    O.RelativeMargin eta (patternValue G hG (originalCut G S) (originalCut_subset G S) N.limit) := by
  apply O.normalized_relativeMargin
    (fun n e => N.counts n (Data.retainedEdge (originalCut G S) hG.isAcyclic
      (originalCut_subset G S) e)) (fun n => ∑e,N.counts n e) _ N.total_diverges
  · intro e
    exact N.converges _
  · exact Filter.Eventually.of_forall hord

/-- The actual major-cut ordered data, with root inherited by contraction. -/
noncomputable def majorData : Data (quotient G N.majorCut) :=
  O.coarsen G N.majorCut (originalCut G S) N.majorCut_subset_sites hG (originalCut_subset G S)

 theorem major_limit_positive (e : (quotient G N.majorCut).edgeSet) :
    0<patternValue G hG N.majorCut N.majorCut_subset_edges N.limit e := by
  have he := ((selectedEdgeEquiv G N.majorCut hG.isAcyclic N.majorCut_subset_edges).symm e).property
  exact (ComponentSubdivision.mem_majorEdges G N.limit _).mp he

 theorem major_limit_relativeMargin [Fintype (quotient G N.majorCut).edgeSet]
    (eta : ℝ) (heta : 0<eta) (hord : OrderedBad G S hG O N eta) :
    (majorData G S hG O N).RelativeMargin eta
      (patternValue G hG N.majorCut N.majorCut_subset_edges N.limit) := by
  classical
  letI : Fintype (quotient (quotient G (originalCut G S))
    (coarseEdges G N.majorCut (originalCut G S))).edgeSet := Fintype.ofFinite _
  have hm := Data.coarsen_relativeMargin G N.majorCut (originalCut G S)
    N.majorCut_subset_sites hG (originalCut_subset G S) O eta (by linarith)
    (patternValue G hG (originalCut G S) (originalCut_subset G S) N.limit)
    (fun e => N.limit_nonneg _) (pattern_limit_relativeMargin G S hG O N eta hord)
  rw [coarsened_patternValue] at hm
  exact hm

/-- The inherited positive proportions have a strict earlier-nonancestor gap,
including cases where the earlier set is empty. -/
theorem major_limit_strict [Fintype (quotient G N.majorCut).edgeSet]
    (eta : ℝ) (heta : 0<eta) (hord : OrderedBad G S hG O N eta) :
    ∀e,∑f∈(majorData G S hG O N).earlier e,
      patternValue G hG N.majorCut N.majorCut_subset_edges N.limit f <
      patternValue G hG N.majorCut N.majorCut_subset_edges N.limit e :=
  strict_earlier_sum_of_relative_margin _ (major_limit_positive G S hG N) _ eta heta
    (major_limit_relativeMargin G S hG O N eta heta hord)

end ExactPath.OrderedPattern
