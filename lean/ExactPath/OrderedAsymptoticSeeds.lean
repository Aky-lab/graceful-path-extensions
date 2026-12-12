import ExactPath.OrderedPatternMinorMargins
import ExactPath.FourLeafPatternStubs

/-! # Actual minor seeds from strict-site ordered induction -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentAbsorption ComponentSubdivision ComponentMinorPattern Filter
universe u
/-- Equality of the actual cut changes only component names, not a margin
finiteness statement. All finite enumerations are accepted. -/
theorem finite_margin_change_cut {W : Type u} [Fintype W] (H : SimpleGraph W)
    [Fintype H.edgeSet] (hH : H.IsTree) (F K : Set (Sym2 W))
    (hF : F ⊆ H.edgeSet) (hK : K ⊆ H.edgeSet) (heq : F=K)
    (P : (H.edgeSet → ℕ) → Prop) (eta : ℝ)
    (hall : ∀ [Fintype (quotient H F).edgeSet] (A : Data (quotient H F)),
      ({m | P m ∧ A.RelativeMargin eta (patternValue H hH F hF
        (fun e => ((m e+1:ℕ):ℝ)))} : Set (H.edgeSet → ℕ)).Finite)
    [Fintype (quotient H K).edgeSet] (A : Data (quotient H K)) :
    ({m | P m ∧ A.RelativeMargin eta (patternValue H hH K hK
      (fun e => ((m e+1:ℕ):ℝ)))} : Set (H.edgeSet → ℕ)).Finite := by
  subst K
  exact hall A

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree)
  [Fintype (quotient G (originalCut G S)).edgeSet]
  (D : Data (quotient G (originalCut G S))) (eta : ℝ)
  (N : FourLeafPattern.NormalizedBad G S)

 theorem ordered_varying_seed_eventually_alpha (heta : 0≤1+eta)
    (ih : SmallerOrdered G S eta) (hord : OrderedBad G S hG D N eta)
    (O : Orientation G) (c : Component G N.majorCut)
    (hc : (actualSites G N.majorCut (originalCut G S) c).Nonempty) :
    ∀ᶠ i in atTop,Alpha (seedGraph G N.majorCut O (N.counts i) c) := by
  classical
  letI : Fintype (Fiber G N.majorCut c) := Fintype.ofFinite _
  letI : Fintype (componentGraph G N.majorCut c).edgeSet := Fintype.ofFinite _
  have ht := componentGraph_isTree G N.majorCut hG.isAcyclic c
  have hcut := actualSites_cut G N.majorCut (originalCut G S) (originalCut_subset G S) c
  have hcard : Nat.card (actualSites G N.majorCut (originalCut G S) c)<Nat.card S := by
    simpa only [originalCut_card] using actualSites_card_lt G N.majorCut (originalCut G S)
      (originalCut_subset G S) c N.majorCut_subset_sites hG N.majorCut_nonempty
  have hall : ∀ [Fintype (quotient (componentGraph G N.majorCut c)
      (originalCut (componentGraph G N.majorCut c) (actualSites G N.majorCut (originalCut G S) c))).edgeSet]
      (A : Data (quotient (componentGraph G N.majorCut c)
        (originalCut (componentGraph G N.majorCut c) (actualSites G N.majorCut (originalCut G S) c)))),
      (orderedExceptions (componentGraph G N.majorCut c) (canonicalOrientation _)
        (actualSites G N.majorCut (originalCut G S) c) ht A eta).Finite := by
    intro _ A
    exact ih _ (componentGraph G N.majorCut c) (actualSites G N.majorCut (originalCut G S) c) ht A hcard
  let A := D.minor G N.majorCut (originalCut G S) N.majorCut_subset_sites hG (originalCut_subset G S) c
  have hfinite := finite_margin_change_cut (componentGraph G N.majorCut c) ht
    (originalCut (componentGraph G N.majorCut c) (actualSites G N.majorCut (originalCut G S) c))
    (minorSites G N.majorCut (originalCut G S) c) (originalCut_subset _ _)
    (minorSites_subset G N.majorCut (originalCut G S) (originalCut_subset G S) c) hcut
    (fun m => m ∈ alphaExceptions (componentGraph G N.majorCut c) (canonicalOrientation _)
      (actualSites G N.majorCut (originalCut G S) c)) eta hall A
  obtain ⟨e,he⟩ := hc
  obtain ⟨B,hB⟩ := (hfinite.image (fun m => m e)).bddAbove
  have hd := N.divergent (seedEdge G N.majorCut c e)
    ((originalCut_mem G S _).mp he)
  filter_upwards [(tendsto_atTop.mp hd) (B+1)] with i hi
  have ha : Alpha (graph (componentGraph G N.majorCut c) (canonicalOrientation _)
      (fun f => N.counts i (seedEdge G N.majorCut c f))) := by
    by_contra hn
    have hm : (fun f => N.counts i (seedEdge G N.majorCut c f)) ∈
        {m | m ∈ alphaExceptions (componentGraph G N.majorCut c) (canonicalOrientation _)
          (actualSites G N.majorCut (originalCut G S) c) ∧ A.RelativeMargin eta
          (patternValue (componentGraph G N.majorCut c) ht
            (minorSites G N.majorCut (originalCut G S) c)
            (minorSites_subset G N.majorCut (originalCut G S) (originalCut_subset G S) c)
            (fun f => ((m f+1:ℕ):ℝ)))} := by
      refine ⟨⟨?_,hn⟩,?_⟩
      · intro f hf
        exact N.zero_off_sites i _ ((originalCut_mem G S _).not.mp hf)
      · exact minor_relativeMargin G N.majorCut (originalCut G S) N.majorCut_subset_sites hG
          (originalCut_subset G S) c D eta heta (fun f => ((N.counts i f+1:ℕ):ℝ))
          (fun _ => Nat.cast_nonneg _) (hord i)
    have hle := hB ⟨_,hm,rfl⟩
    change N.counts i (seedEdge G N.majorCut c e) ≤ B at hle
    omega
  exact (alpha_iso_iff (orientationIso (componentGraph G N.majorCut c)
    (seedOrientation G N.majorCut O c) (canonicalOrientation _)
      (fun f => N.counts i (seedEdge G N.majorCut c f)))).mpr ha

end ExactPath.OrderedPattern
