import ExactPath.TwoPointPath
import ExactPath.PathOrdersGraph

/-! # The first-pair theorem on actual path graphs -/
namespace ExactPath
namespace IsAlphaPathOrder

/-- Ordinary ranks of the alpha labeling constructed from a numeric order. -/
theorem toAlphaLabeling_value {a b : ℕ} {f : ℕ → ℕ}
    (h : IsAlphaPathOrder a b f) (hn : 0<a+b) (i : Fin (a+b)) :
    (((h.toAlphaIndexing hn).toAlphaLabeling).label i).val =
      if i.val%2=0 then f i.val else a+b-1-f i.val := by
  have hi := h.toAlphaIndexing_index hn i
  have hs := h.toAlphaIndexing_isLeft hn i
  change (classRankEquiv a b ((h.toAlphaIndexing hn).vertex i)).val = _
  cases hv : (h.toAlphaIndexing hn).vertex i with
  | inl j =>
    have he : i.val%2=0 := by simpa [hv] using hs.symm
    simp only [hv, classIndex, Sum.elim_inl] at hi
    simp only [classRank_inl, he, if_true, hi]
  | inr j =>
    have he : ¬i.val%2=0 := by simpa [hv] using hs.symm
    simp only [hv, classIndex, Sum.elim_inr] at hi
    simp only [classRank_inr, he, if_false, hi]

end IsAlphaPathOrder
namespace TwoPointPath

/-- Convert a numeric `(x,0)` order into the ordinary-rank first-pair form. -/
theorem exists_labeling_of_order {p x : ℕ} {f : ℕ → ℕ} (hp : 0<p)
    (hf : IsAlphaPathOrder (p+1) p f)
    (hf0 : f 0=x) (hf1 : f 1=0) (hflast : f (2*p)=p-x) :
    ∃ g : AlphaLabeling (SimpleGraph.pathGraph (2*p+1)) (2*p),
      g.cut=p ∧
      (g.label ⟨0, by omega⟩).val=p+x ∧
      (g.label ⟨1, by omega⟩).val=p-1 ∧
      (g.label ⟨2*p, by omega⟩).val=2*p-x := by
  have hx : x≤p := by have := hf.low.maps_lt 0 (by omega); simpa [hf0] using this
  have hrf := hf.reflect_alpha
  have hn : 0<(p+1)+p := by omega
  let a := (hrf.toAlphaIndexing hn).toAlphaLabeling
  have hmain : ∀ (h0 : 0<(p+1)+p) (h1 : 1<(p+1)+p) (hl : 2*p<(p+1)+p),
      ∃ g : AlphaLabeling (SimpleGraph.pathGraph ((p+1)+p)) ((p+1)+p-1),
      g.cut=p ∧
      (g.label ⟨0, h0⟩).val=p+x ∧
      (g.label ⟨1, h1⟩).val=p-1 ∧
      (g.label ⟨2*p, hl⟩).val=2*p-x := by
    intro h0 h1 hl
    refine ⟨a.complement, ?_, ?_, ?_, ?_⟩
    · change ((p+1)+p-1)+1-(p+1)=p; omega
    all_goals
      change (Fin.revPerm (a.label _)).val = _
      rw [rev_value]
      dsimp [a]
      rw [IsAlphaPathOrder.toAlphaLabeling_value]
      simp only [IsAlphaPathOrder.reflect]
      split_ifs <;> simp_all <;> omega
  rw [show (p+1)+p=2*p+1 by omega, show 2*p+1-1=2*p by omega] at hmain
  exact hmain (by omega) (by omega) (by omega)

/-- At all sufficiently large widths the actual odd path has the prescribed
first two ranks and the complementary majority-class endpoint. -/
theorem exists_eventual_labeling (x : ℕ) :
    ∃ P, ∀ p, P≤p → ∃ (hp : 0<p) (g :
      AlphaLabeling (SimpleGraph.pathGraph (2*p+1)) (2*p)),
      g.cut=p ∧
      (g.label ⟨0, by omega⟩).val=p+x ∧
      (g.label ⟨1, by omega⟩).val=p-1 ∧
      (g.label ⟨2*p, by omega⟩).val=2*p-x := by
  obtain ⟨Q, hQ⟩ := exists_eventual x
  refine ⟨Q+1, ?_⟩
  intro p hp
  obtain ⟨f, hf, hf0, hf1, hflast⟩ := hQ p (by omega)
  refine ⟨by omega, ?_⟩
  exact exists_labeling_of_order (by omega) hf hf0 hf1 hflast

end TwoPointPath
end ExactPath
