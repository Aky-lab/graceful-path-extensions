import ExactPath.OrdinarySitesQuotient
import ExactPath.MultiscaleFixedCountsScale

/-! # Ordinary corrected allocation retaining the actual graceful quotient -/
noncomputable section
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern
  FourLeafPattern DecoratedContraction Filter Asymptotics MultiscaleAllocation
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)]
  (P : Cut G D.majorCut) (central : P.Major) (hc : P.encoding.parent central.val=P.root)

structure GracefulAllocation (q : Component G D.majorCut → ℕ) (B : ℕ) where
  counts : P.Major → ℕ
  minimum : ∀ e,6≤counts e
  size : ℕ
  labeling : GracefulLabeling ((layout P.encoding (fun _ => 0) central hc).quotient counts) size
  corrected : ∀ᶠ t in atTop,∃ H : ℕ,∃ p : Fin (size+1) → ℕ,
    ∃ delta : Fin (Fintype.card P.Major) → ℤ,
      Nonempty (CorrectedComparableBaseline
        (DecoratedSparse.allocationName P.encoding (fun _ => 0) central hc counts labeling)
        H p (namedActualTotal G S D P central t) delta) ∧
      (∀ j,p j≤1) ∧
      (∀ i,(preparedOrder G S D q t i+1)%2=
        p (QuotientPacket.depth labeling
          (seedPiece central counts (fun e => by have := minimum e; omega) i))%2) ∧
      100*((((size+1:ℕ):ℝ))+1)^2*((preparedBound G S D B t:ℝ)+1)+
        200*((Fintype.card P.Major:ℝ)+1)^2*(∑ g,|(delta g:ℝ)|)≤(H/(size+1):ℕ)

set_option maxHeartbeats 1600000 in
theorem allocation_of_fixed_quotient (hG : G.IsTree)
    (K : ℕ) (hK : 0<K) (k : P.Major → ℕ) (hk : ∀ e,6≤k e)
    (happrox : ∀ e,|(k e:ℝ)-(K:ℝ)*majorLimit G S D P e|<epsilon (Fintype.card P.Major))
    {h : ℕ} (g : GracefulLabeling ((layout P.encoding (fun _ => 0) central hc).quotient k) h)
    (q : Component G D.majorCut → ℕ) (B : ℕ) :
    Nonempty (GracefulAllocation G S D P central hc q B) := by
  classical
  let index : P.Major ≃ Fin (Fintype.card P.Major) := DecoratedSparse.groupIndex
  let total := namedActualTotal G S D P central
  let major : ℕ → ℝ := fun t => ((∑ e,D.counts t e:ℕ):ℝ)
  let v := fun j => majorLimit G S D P (index.symm j)
  have hmajor : Tendsto major atTop atTop := tendsto_natCast_atTop_atTop.comp D.total_diverges
  have hlim : ∀ j,Tendsto (fun t => (total t j:ℝ)/major t) atTop (nhds (v j)) :=
    fun j => actualGroupTotal_ratio G S hG D P central (index.symm j)
  obtain ⟨hX,hC,E,hE,_,herr⟩ := fixed_scale_parameters total major
    (fun t => (preparedBound G S D B t:ℝ)) v K hK (fun j => k (index.symm j))
    (fun j => (happrox (index.symm j)).le) hmajor hlim (preparedBound_sublinear G S D B)
  let X := fun t => major t/(K:ℝ)
  let d := QuotientPacket.depth g
  have herr' : ∀ᶠ t in atTop,∀ j,
      |(total t j:ℝ)-(∑ z,if ComparableContraction.depthName index k d z=j then (1:ℝ) else 0)*X t|
        ≤epsilon (Fintype.card P.Major)*X t+E t := by
    filter_upwards [herr] with t ht
    intro j
    have hh : (∑ z,if ComparableContraction.depthName index k d z=j then (1:ℝ) else 0)=
        (k (index.symm j):ℝ) := by
      exact_mod_cast ComparableContraction.depth_name_counts index k d j
    rw [hh]
    exact ht j
  refine ⟨⟨k,hk,h,g,?_⟩⟩
  exact eventually_depth_corrected index central k (fun e => by have := hk e; omega) d
    (fun t i => preparedOrder G S D q t i+1) total X (preparedBound G S D B) E hX hC hE herr'

end ExactPath.OrdinarySites
