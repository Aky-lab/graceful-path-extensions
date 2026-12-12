import ExactPath.SeedPacketPermutation
import ExactPath.DiscrepancyPortPermutation

namespace ExactPath.NestedPacket
universe u
variable {h : ℕ} {R : Type u} {H : SimpleGraph R} {n₀ : ℕ}
  {V : Fin h → Type u} {G : ∀ i, SimpleGraph (V i)} {n : Fin h → ℕ}

 theorem seedPacketLow_reindex (F₀ : AlphaLabeling H n₀)
    (f : ∀ i,AlphaLabeling (G i) (n i)) (parent : Fin h → R)
    (mark : ∀ i,V i) (t : Fin h → ℕ) (e : Equiv.Perm (Fin h)) :
    seedPacketLow F₀ (fun i => f (e i)) (fun i => parent (e i))
      (fun i => mark (e i)) (fun i => t (e i)) =
    Discrepancy.permutedLeft (seedMarkedWidths F₀ f mark t) (seedOtherWidths F₀ f mark t)
      (seedParentSides F₀ parent) (packetIndexPerm e) := by
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ i =>
    simp [seedPacketLow,Discrepancy.permutedLeft,seedMarkedWidths,seedOtherWidths,
      seedParentSides,prescribedLowWidth]

 theorem seedPacketHigh_reindex (F₀ : AlphaLabeling H n₀)
    (f : ∀ i,AlphaLabeling (G i) (n i)) (parent : Fin h → R)
    (mark : ∀ i,V i) (t : Fin h → ℕ) (e : Equiv.Perm (Fin h)) :
    seedPacketHigh F₀ (fun i => f (e i)) (fun i => parent (e i))
      (fun i => mark (e i)) (fun i => t (e i)) =
    Discrepancy.permutedRight (seedMarkedWidths F₀ f mark t) (seedOtherWidths F₀ f mark t)
      (seedParentSides F₀ parent) (packetIndexPerm e) := by
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ i =>
    simp [seedPacketHigh,Discrepancy.permutedRight,seedMarkedWidths,seedOtherWidths,
      seedParentSides,prescribedHighWidth]

/-- Fixed seeds and lengths yield the original named packet. The ordering,
local port labelings and graph transport are all constructed internally. -/
theorem exists_seed_packet_graceful_of_width_bounds
    (F₀ : AlphaLabeling H n₀) (f : ∀ i,AlphaLabeling (G i) (n i))
    (parent : Fin h → R) (mark : ∀ i,V i) (t : Fin h → ℕ) (c : ℕ) (lo hi : ℝ)
    (hn : ∀ i,n i+1≤c)
    (hxlo : ∀ i,Discrepancy.boundaryAllowance (hi-lo) c+2*c+3≤F₀.outward (parent i))
    (hxhi : ∀ i,F₀.outward (parent i)≤Discrepancy.boundaryAllowance (hi-lo) c+4*c+3)
    (hW : ∀ i,4*Discrepancy.boundaryAllowance (hi-lo) c+9*c+8≤(f i).classSize (mark i)+t i)
    (hlo : ∀ j,lo≤((seedMarkedWidths F₀ f mark t j : ℝ)+
      (seedOtherWidths F₀ f mark t j : ℝ))/2)
    (hhi : ∀ j,((seedMarkedWidths F₀ f mark t j : ℝ)+
      (seedOtherWidths F₀ f mark t j : ℝ))/2≤hi)
    (hroot : |((F₀.cut : ℝ)-((n₀+1-F₀.cut : ℕ) : ℝ))/2|≤c)
    (herr : ∀ i,|Discrepancy.markedError ((f i).classSize (mark i)+t i)
      (n i+2*t i+1-((f i).classSize (mark i)+t i))
      (F₀.toAlphaIndexing.vertex (parent i)).isLeft|≤(c : ℝ)/2) :
    ∃ hp : ∀ i,0<2*t i,
      Graceful (packetGraph (seedPacketVertex R V t) (seedPacketGraph H G mark t)
        parent (fun i => pendantTip (2*t i) (hp i))) := by
  classical
  obtain ⟨e,hB⟩ := Discrepancy.exists_arm_permuted_boundaries
    (seedMarkedWidths F₀ f mark t) (seedOtherWidths F₀ f mark t)
    (seedParentSides F₀ parent) lo hi (c : ℝ) hlo hhi (Nat.cast_nonneg c) hroot herr
  have hb : ∀ i,
      let a := seedPacketLow F₀ (fun i => f (e i)) (fun i => parent (e i))
        (fun i => mark (e i)) (fun i => t (e i))
      let b := seedPacketHigh F₀ (fun i => f (e i)) (fun i => parent (e i))
        (fun i => mark (e i)) (fun i => t (e i))
      let B := portBoundary a b i (F₀.toAlphaIndexing.vertex (parent (e i))).isLeft
      let d := innerOrder (fun j => a j+b j) (physicalVacancyAssignment h i).castSucc
      B≤d+Discrepancy.boundaryAllowance (hi-lo) c ∧
        d≤B+Discrepancy.boundaryAllowance (hi-lo) c := by
    intro i
    dsimp only
    rw [seedPacketLow_reindex,seedPacketHigh_reindex]
    exact hB i _
  obtain ⟨hp,hg⟩ := exists_seed_packet_graceful F₀ (fun i => f (e i))
    (fun i => parent (e i)) (fun i => mark (e i)) (fun i => t (e i))
    (Discrepancy.boundaryAllowance (hi-lo) c) c
    (fun i => hn (e i)) (fun i => hxlo (e i)) (fun i => hxhi (e i))
    (fun i => hW (e i)) hb
  have hp' : ∀ i,0<2*t i := fun i => by simpa using hp (e.symm i)
  refine ⟨hp',?_⟩
  exact (graceful_iso_iff (seedPacketReindexIso H G parent mark t hp' e)).mp hg

end ExactPath.NestedPacket
