import ExactPath.FourLeafPatternSeeds

/-! # Exact major-group totals and their positive limiting ratios -/
noncomputable section
namespace ExactPath.FourLeafPattern
attribute [local instance] Classical.propDecidable
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern
  Filter Asymptotics Topology
open scoped BigOperators
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)

def originalOrder (t : ℕ) (c : Component G D.majorCut) : ℕ :=
  Nat.card (SeedVertex G D.majorCut (D.counts t) c)

include hG in
theorem originalOrder_le (t : ℕ) (c : Component G D.majorCut) :
    originalOrder G S D t c≤seedOrderBound G S D t :=
  seed_order_le G D.majorCut hG.isAcyclic (D.counts t) c

include hG in
theorem originalOrder_pos (t : ℕ) (c : Component G D.majorCut) :
    0<originalOrder G S D t c := by
  letI : Nonempty (Fiber G D.majorCut c) :=
    (componentGraph_isTree G D.majorCut hG.isAcyclic c).connected.nonempty
  exact Nat.card_pos

include hG in
theorem originalOrder_sublinear (c : Component G D.majorCut) :
    (fun t => (originalOrder G S D t c:ℝ)) =o[atTop]
      (fun t => ((∑ e,D.counts t e:ℕ):ℝ)) := by
  have hb : (fun t => (originalOrder G S D t c:ℝ)) =O[atTop]
      (fun t => (seedOrderBound G S D t:ℝ)) :=
    IsBigO.of_bound' (Filter.Eventually.of_forall (fun t => by
      simpa only [Real.norm_natCast] using
        (Nat.cast_le.mpr (originalOrder_le G S hG D t c) :
          (originalOrder G S D t c:ℝ)≤(seedOrderBound G S D t:ℝ))))
  exact hb.trans_isLittleO (seedOrderBound_sublinear G S D)

variable (P : Cut G D.majorCut)

def majorCount (t : ℕ) (e : P.Major) := D.counts t (P.majorEdge D.majorCut_subset_edges e)
def majorLimit (e : P.Major) := D.limit (P.majorEdge D.majorCut_subset_edges e)

theorem majorLimit_pos (e : P.Major) : 0<majorLimit G S D P e :=
  (mem_majorEdges G D.limit _).mp (P.majorEquiv e).property

theorem majorCount_diverges (e : P.Major) :
    Tendsto (fun t => majorCount G S D P t e) atTop atTop :=
  D.divergent _ ((originalCut_mem G S _).mp
    (D.majorCut_subset_sites (P.majorEquiv e).property))

def actualGroupTotal (central : P.Major) (t : ℕ) (e : P.Major) : ℕ :=
  majorCount G S D P t e+originalOrder G S D t e.val+
    if e=central then originalOrder G S D t P.root else 0

include hG in
theorem actualGroupTotal_ratio (central : P.Major) (e : P.Major) :
    Tendsto (fun t => (actualGroupTotal G S D P central t e:ℝ)/
      ((∑ f,D.counts t f:ℕ):ℝ)) atTop (𝓝 (majorLimit G S D P e)) := by
  have hl := D.converges (P.majorEdge D.majorCut_subset_edges e)
  have hc := (originalOrder_sublinear G S hG D e.val).tendsto_div_nhds_zero
  have hr := (originalOrder_sublinear G S hG D P.root).tendsto_div_nhds_zero
  by_cases he : e=central
  · simpa only [actualGroupTotal,he,if_pos,Nat.cast_add,add_div,add_zero,
      SubdivisionSubsequence.ratio,majorCount,majorLimit] using (hl.add hc).add hr
  · simpa only [actualGroupTotal,he,if_neg,if_false,Nat.cast_add,Nat.cast_zero,zero_div,add_zero,add_div,
      SubdivisionSubsequence.ratio,majorCount,majorLimit] using hl.add hc

/-- Moving a fixed stub from a major connector into its endpoint seed leaves
the exact allocation group total unchanged. -/
theorem stub_group_total (central : P.Major) (q : Component G D.majorCut → ℕ)
    (t : ℕ) (e : P.Major)
    (henough : q e.val+(if e=central then q P.root else 0)≤majorCount G S D P t e) :
    (majorCount G S D P t e-q e.val-(if e=central then q P.root else 0))+
      (originalOrder G S D t e.val+q e.val)+
      (if e=central then originalOrder G S D t P.root+q P.root else 0)=
        actualGroupTotal G S D P central t e := by
  dsimp only [actualGroupTotal]
  split_ifs at * <;> omega

theorem eventually_positive_residual (central : P.Major)
    (q : Component G D.majorCut → ℕ) :
    ∀ᶠ t in atTop,∀ e : P.Major,
      0<majorCount G S D P t e-q e.val-(if e=central then q P.root else 0) := by
  classical
  apply Filter.eventually_all.mpr
  intro e
  filter_upwards [(majorCount_diverges G S D P e).eventually
    (eventually_ge_atTop (q e.val+(if e=central then q P.root else 0)+1))] with t ht
  omega

end ExactPath.FourLeafPattern
