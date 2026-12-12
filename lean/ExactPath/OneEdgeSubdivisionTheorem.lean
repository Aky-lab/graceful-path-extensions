import ExactPath.OneEdgeSubdivisionLabeling
import ExactPath.ConnectorGraph
import ExactPath.RootedTailTheorem

/-! Every sufficiently long literal connector between arbitrary finite trees
has an alpha labeling. The length parameter counts internal vertices. -/
namespace ExactPath
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  {n m : ℕ}

/-- The even-internal-vertex construction transported to the fixed connector graph. -/
theorem alpha_connector_even_eventually (f : AlphaLabeling G n)
    (g : AlphaLabeling H m) (r : V) (w : W) :
    ∃ K, ∀ k, K≤k → k%2=0 → Alpha (connectorGraph G H r w k) := by
  obtain ⟨K,hK⟩ := alpha_join_pendants_even_eventually f g r w
  refine ⟨K,?_⟩
  intro k hk he
  obtain ⟨l,j,hl,hj,hsize,hα⟩ := hK k hk he
  have result := (alpha_iso_iff (pendantJoinConnectorIso G H r w l j hl hj)).mp hα
  rw [hsize] at result
  exact result

/-- Two alpha graphs can be joined by every sufficiently long connector,
including both parities of its internal-vertex count. -/
theorem alpha_connector_eventually_of_alpha (f : AlphaLabeling G n)
    (g : AlphaLabeling H m) (r : V) (w : W) :
    ∃ K, ∀ k, K≤k → Alpha (connectorGraph G H r w k) := by
  obtain ⟨E,hE⟩ := alpha_connector_even_eventually f g r w
  obtain ⟨f,hr⟩ := exists_low_mark_labeling f r
  let t := 2*(f.label r).val+1
  have ht : 2*(f.label r).val<t := by dsimp [t]; omega
  have hpos : 0<2*t+1 := by omega
  obtain ⟨F,_,_⟩ := exists_rank_preserving_odd_pendant f r hr t ht
  obtain ⟨O,hO⟩ := alpha_connector_even_eventually F g (pendantTip (2*t+1) hpos) w
  refine ⟨max E (2*t+1+O),?_⟩
  intro k hk
  by_cases he : k%2=0
  · exact hE k (by omega) he
  · have hbound : O≤k-(2*t+1) := by omega
    have hparity : (k-(2*t+1))%2=0 := by omega
    have hα := hO (k-(2*t+1)) hbound hparity
    have result := (alpha_iso_iff (connectorAbsorbLeftIso G H r w (2*t+1)
      (k-(2*t+1)) hpos)).mp hα
    rw [show 2*t+1+(k-(2*t+1))=k by omega] at result
    exact result

/-- Arbitrary finite rooted trees can be joined by every sufficiently long
path. No alpha or graceful labeling is assumed for either original tree. -/
theorem alpha_connector_eventually [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W)
    (hG : G.IsTree) (hH : H.IsTree) :
    ∃ K, ∀ k, K≤k → Alpha (connectorGraph G H r w k) := by
  obtain ⟨l,hl,n,⟨f⟩⟩ := exists_alpha_tail_seed G r hG
  obtain ⟨j,hj,m,⟨g⟩⟩ := exists_alpha_tail_seed H w hH
  obtain ⟨K,hK⟩ := alpha_connector_eventually_of_alpha f g
    (pendantTip l hl) (pendantTip j hj)
  refine ⟨l+j+K,?_⟩
  intro k hk
  have hα := hK (k-(l+j)) (by omega)
  have h₁ := (alpha_iso_iff (connectorAbsorbLeftIso G (pendantGraph H w j)
    r (pendantTip j hj) l (k-(l+j)) hl)).mp hα
  have h₂ := (alpha_iso_iff (connectorSwapIso G (pendantGraph H w j)
    r (pendantTip j hj) (l+(k-(l+j))))).mp h₁
  have h₃ := (alpha_iso_iff (connectorAbsorbLeftIso H G w r
    j (l+(k-(l+j))) hj)).mp h₂
  have h₄ := (alpha_iso_iff (connectorSwapIso H G w r
    (j+(l+(k-(l+j)))))).mp h₃
  rw [show j+(l+(k-(l+j)))=k by omega] at h₄
  exact h₄

end ExactPath
