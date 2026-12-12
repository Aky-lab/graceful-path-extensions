import ExactPath.ValleyPatternSequence
import ExactPath.ValleyPatternAdmissibilityCongr
import ExactPath.ValleyAsymptoticGuards

namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentAbsorption ComponentSubdivision Filter Topology
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
  (P : LeafSpine H) (hH : H.IsTree)

theorem LeafSpine.admissible_div (w : Sym2 W → ℝ) (ha : P.Admissible H hH w)
    (c : ℝ) (hc : 0≤c) : P.Admissible H hH (fun e=>w e/c) := by
  constructor
  · intro v y hy
    exact div_le_div_of_nonneg_right (ha.1 v y hy) hc
  · simpa only [List.map_map,Function.comp_def] using ha.2.divide c hc

theorem LeafSpine.admissible_of_tendsto (w : ℕ → Sym2 W → ℝ) (v : Sym2 W → ℝ)
    (ha : ∀i,P.Admissible H hH (w i))
    (hl : ∀e,Tendsto (fun i=>w i e) atTop (𝓝 (v e))) :
    P.Admissible H hH v := by
  constructor
  · exact guards_of_tendsto H P.toSpine w v hl (fun i=>(ha i).1)
  · exact RealValleyList.of_tendsto (P.armList H hH)
      (fun i a=>w i s(a.val,P.toSpine.attachment H a))
      (fun a=>v s(a.val,P.toSpine.attachment H a))
      (tendsto_pi_nhds.mpr (fun a=>hl _)) (fun i=>(ha i).2)

variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : FourLeafPattern.NormalizedBad G S)

noncomputable def normalizedRawLimit : Sym2 V → ℝ :=
  fun e=>if he : e∈G.edgeSet then D.limit ⟨e,he⟩ else 0

@[simp] theorem normalizedRawLimit_edge (e : G.edgeSet) :
    normalizedRawLimit G S D e.val=D.limit e := by
  simp only [normalizedRawLimit,dif_pos e.property]

theorem normalizedRawLimit_tendsto (e : Sym2 V) :
    Tendsto (fun i=>physicalWeight G (D.counts i) e/((∑ f,D.counts i f:ℕ):ℝ))
      atTop (𝓝 (normalizedRawLimit G S D e)) := by
  by_cases he : e∈G.edgeSet
  · have hh := (D.converges ⟨e,he⟩).add
      ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp D.total_diverges)
    simpa only [physicalWeight,normalizedRawLimit,dif_pos he,Nat.cast_add,Nat.cast_one,
      add_div,SubdivisionSubsequence.ratio,Function.comp_apply,add_zero] using hh
  · simpa only [physicalWeight,normalizedRawLimit,dif_neg he,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))

noncomputable def normalizedPatternLimit : Sym2 (Component G (originalCut G S)) → ℝ :=
  quotientRawWeight G (originalCut G S) hG.isAcyclic (originalCut_subset G S)
    (normalizedRawLimit G S D)

theorem normalizedPatternLimit_tendsto (e : Sym2 (Component G (originalCut G S))) :
    Tendsto (fun i=>patternWeight G S hG (D.counts i) e/((∑ f,D.counts i f:ℕ):ℝ))
      atTop (𝓝 (normalizedPatternLimit G S hG D e)) := by
  unfold normalizedPatternLimit patternWeight quotientRawWeight
  split_ifs with he
  · exact normalizedRawLimit_tendsto G S D _
  · simpa only [zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))

set_option maxHeartbeats 400000 in
theorem normalizedPatternLimit_admissible (P : HostPattern G S)
    (ha : ∀i,CountsAdmissible G S hG P (D.counts i)) :
    letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
    P.Admissible (quotient G (originalCut G S))
      (quotient_isTree G (originalCut G S) hG (originalCut_subset G S))
      (normalizedPatternLimit G S hG D) := by
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  apply LeafSpine.admissible_of_tendsto _ P _
    (fun i e=>patternWeight G S hG (D.counts i) e/((∑f,D.counts i f:ℕ):ℝ))
  · intro i
    exact P.admissible_div _ _ _ (ha i) _ (Nat.cast_nonneg _)
  · exact normalizedPatternLimit_tendsto G S hG D

end ExactPath.ValleyPattern
