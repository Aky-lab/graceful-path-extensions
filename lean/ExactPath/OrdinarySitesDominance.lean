import ExactPath.FourLeafPatternSeedData
import ExactPath.FourLeafPatternPreparedLift

/-! # Actual major connectors eventually dominate every uniform seed bound -/
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient FourLeafPattern Filter Asymptotics Topology
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (D : NormalizedBad G S) (P : Cut G D.majorCut)

theorem eventually_major_dominates (B A b : ℕ) (e : P.Major) :
    ∀ᶠ t in atTop,A*preparedBound G S D B t+b≤majorCount G S D P t e := by
  have hC := (preparedBound_sublinear G S D B).tendsto_div_nhds_zero
  have hb := (tendsto_const_div_atTop_nhds_zero_nat (b:ℝ)).comp D.total_diverges
  have hf := (hC.const_mul (A:ℝ)).add hb
  simp only [mul_zero,add_zero,Function.comp_apply] at hf
  have hh := hf.eventually_lt (D.converges (P.majorEdge D.majorCut_subset_edges e))
    (majorLimit_pos G S D P e)
  filter_upwards [hh,D.total_diverges.eventually (eventually_ge_atTop 1)] with t ht htotal
  have hden : (0:ℝ)<((∑ f,D.counts t f:ℕ):ℝ) := by exact_mod_cast (by omega : 0<∑ f,D.counts t f)
  have hr : ((A*preparedBound G S D B t+b:ℕ):ℝ)/((∑ f,D.counts t f:ℕ):ℝ)<
      (majorCount G S D P t e:ℝ)/((∑ f,D.counts t f:ℕ):ℝ) := by
    simpa only [SubdivisionSubsequence.ratio,majorCount,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc] using ht
  have hn : A*preparedBound G S D B t+b<majorCount G S D P t e := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp hr
  exact hn.le

theorem eventually_connector_margin (central : P.Major)
    (q : Component G D.majorCut → ℕ) (B : ℕ) (hq : ∀ c,q c≤B) :
    ∀ᶠ t in atTop,∀ e : P.Major,
      14*preparedBound G S D B t+24≤residualLength G S D P central q t e+1 := by
  classical
  apply Filter.eventually_all.mpr
  intro e
  filter_upwards [eventually_major_dominates G S D P B 14 (24+2*B) e] with t ht
  have hchild := hq e.val
  have hroot := hq P.root
  unfold residualLength
  split_ifs <;> omega

end ExactPath.OrdinarySites
