import ExactPath.OrderedSchedulingOperationalMachine

/-! Order ranks of actual root neighbors. This is mathematical justification
for the separately charged traversal assigning a three-bit mask to branches. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def neighborRank (r w : Fin n) : ℕ :=
  ((G.neighborFinset r).filter (fun u => u<w)).card

 theorem neighborRank_strict {r u v : Fin n} (hu : G.Adj r u) (huv : u<v) :
    neighborRank G r u < neighborRank G r v := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1,lt_trans hx.2 huv⟩
  · intro he
    have hmem : u ∈ (G.neighborFinset r).filter (fun x => x<v) := by
      simp [hu,huv]
    rw [← he] at hmem
    simp at hmem

 theorem neighborRank_lt_degree {r w : Fin n} (hw : G.Adj r w) :
    neighborRank G r w < G.degree r := by
  change ((G.neighborFinset r).filter (fun u => u<w)).card < (G.neighborFinset r).card
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro he
  have hmem : w ∈ G.neighborFinset r := by simpa using hw
  rw [← he] at hmem
  simp at hmem

 theorem neighborRank_injective {r u v : Fin n} (hu : G.Adj r u) (hv : G.Adj r v)
    (h : neighborRank G r u=neighborRank G r v) : u=v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · have := neighborRank_strict G hu hlt
    omega
  · exact heq
  · have := neighborRank_strict G hv hgt
    omega

 theorem neighborRank_lt_three {r w : Fin n} (hdeg : G.degree r≤3) (hw : G.Adj r w) :
    neighborRank G r w<3 := lt_of_lt_of_le (neighborRank_lt_degree G hw) hdeg

end ExactPath.OrderedPattern.Scheduling.Operational
