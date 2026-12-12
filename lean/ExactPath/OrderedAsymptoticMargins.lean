import ExactPath.OrderedPatternMarginTransport
import ExactPath.OrderedBranchApproximation
import ExactPath.SubdivisionSubsequenceRatios

/-! # Relative margins pass from actual positive lengths to normalized limits -/
namespace ExactPath.OrderedPattern
open Filter Topology
open scoped BigOperators

/-- Adding the one endpoint edge to an inserted-vertex count does not alter
its limiting ratio when the common total tends to infinity. -/
theorem successor_ratio_limit {I : Type*} (x : ℕ → I → ℕ) (X : ℕ → ℕ)
    (v : I → ℝ) (hX : Tendsto X atTop atTop)
    (hlim : ∀e,Tendsto (fun n => (x n e:ℝ)/(X n:ℝ)) atTop (𝓝 (v e))) (e : I) :
    Tendsto (fun n => ((x n e+1:ℕ):ℝ)/(X n:ℝ)) atTop (𝓝 (v e)) := by
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hX
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using (hlim e).add hc

/-- The source condition uses positive replacement lengths `x+1`, not counts.
The unit discrepancy vanishes at the same total used in the source assembly. -/
theorem relative_margin_limit {I : Type*} (earlier : I → Finset I)
    (x : ℕ → I → ℕ) (X : ℕ → ℕ) (v : I → ℝ)
    (hX : Tendsto X atTop atTop)
    (hlim : ∀e,Tendsto (fun n => (x n e:ℝ)/(X n:ℝ)) atTop (𝓝 (v e)))
    (eta : ℝ)
    (margin : ∀ᶠ n in atTop,∀ e,
      (1+eta)*(∑f∈earlier e,((x n f+1:ℕ):ℝ))≤((x n e+1:ℕ):ℝ)) :
    ∀e,(1+eta)*(∑f∈earlier e,v f)≤v e := by
  intro e
  have hl := successor_ratio_limit x X v hX hlim
  have hc : Tendsto (fun _ : ℕ => (1+eta:ℝ)) atTop (𝓝 (1+eta)) := tendsto_const_nhds
  have hs := hc.mul (tendsto_finsetSum (earlier e) (fun f _ => hl f))
  apply le_of_tendsto_of_tendsto hs (hl e)
  filter_upwards [margin] with n hn
  have hh := div_le_div_of_nonneg_right (hn e) (Nat.cast_nonneg (X n): (0:ℝ)≤X n)
  simpa only [Finset.sum_div,mul_div_assoc] using hh

namespace Data
open ComponentQuotient
universe u
variable {V : Type u} {G : SimpleGraph V} [Fintype G.edgeSet] (D : Data G)

theorem normalized_relativeMargin (x : ℕ → G.edgeSet → ℕ) (X : ℕ → ℕ)
    (v : G.edgeSet → ℝ) (hX : Tendsto X atTop atTop)
    (hlim : ∀e,Tendsto (fun n => (x n e:ℝ)/(X n:ℝ)) atTop (𝓝 (v e)))
    (eta : ℝ) (margin : ∀ᶠ n in atTop,D.RelativeMargin eta (fun e => ((x n e+1:ℕ):ℝ))) :
    D.RelativeMargin eta v :=
  relative_margin_limit D.earlier x X v hX hlim eta margin

/-- Select exactly the positive-limit actual edges. -/
def positiveEdges (v : G.edgeSet → ℝ) : Set (Sym2 V) :=
  {e | ∃ he : e ∈ G.edgeSet, 0<v ⟨e,he⟩}

 theorem positiveEdges_subset (v : G.edgeSet → ℝ) : positiveEdges v ⊆ G.edgeSet := by
  rintro e ⟨he,_⟩; exact he

/-- The same even simultaneous approximation satisfies every strict ordered
inequality on the actual major-edge quotient, including zero earlier sums. -/
theorem positive_quotient_approximation (hG : G.IsAcyclic)
    (v : G.edgeSet → ℝ) (hv : ∀e,0≤v e) (eta : ℝ) (heta : 0<eta)
    (hmargin : D.RelativeMargin eta v)
    [Fintype (quotient G (positiveEdges v)).edgeSet]
    (eps : ℝ) (heps : 0<eps) (B : ℕ) :
    ∃ K : ℕ,B<K ∧ ∃ k : (quotient G (positiveEdges v)).edgeSet → ℕ,
      (∀e,8≤k e) ∧ (∀e,Even (k e)) ∧
      (∀e,|(k e:ℝ)-(K:ℝ)*v (retainedEdge (positiveEdges v) hG (positiveEdges_subset v) e)|<eps) ∧
      (∀e f,v (retainedEdge (positiveEdges v) hG (positiveEdges_subset v) e)=
        v (retainedEdge (positiveEdges v) hG (positiveEdges_subset v) f) → k e=k f) ∧
      (∀e,∑f∈(D.contract (positiveEdges v) hG (positiveEdges_subset v)).earlier e,k f<k e) ∧
      (∀e,∑f∈(D.contract (positiveEdges v) hG (positiveEdges_subset v)).earlier e,k f/2<k e/2) := by
  have hp : ∀e : (quotient G (positiveEdges v)).edgeSet,
      0<v (retainedEdge (positiveEdges v) hG (positiveEdges_subset v) e) := by
    intro e
    obtain ⟨he,hp⟩ := ((selectedEdgeEquiv G (positiveEdges v) hG
      (positiveEdges_subset v)).symm e).property
    exact hp
  have hm := D.contract_relativeMargin (positiveEdges v) hG (positiveEdges_subset v)
    eta (by linarith) v hv hmargin
  exact exists_large_even_approximation_preserving_earlier_sums _ hp _
    (strict_earlier_sum_of_relative_margin _ hp _ eta heta hm) eps heps B

end Data
end ExactPath.OrderedPattern
