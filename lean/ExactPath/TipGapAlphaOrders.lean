import ExactPath.TipGapThreeTipEquivalence
import ExactPath.ClassIndexChainEquivalence

namespace ExactPath.TipGap
open TreeBranchPattern

/-- The R4 necessity theorem applied to every ordinary graph-level alpha
labeling, through the proved inverse change to independent class indices. -/
theorem three_tip_alpha_order_requires_unit (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i)
    {m : ℕ} (F : AlphaLabeling (starPathGraph n) m)
    (first : classIndex (F.toAlphaIndexing.vertex (tipRay n 0 0)) = 0)
    (last : classDeficit (F.toAlphaIndexing.vertex (tipRay n 1 0)) = 0) : n 2 = 1 :=
  three_tip_extreme_requires_unit n hn F.toAlphaIndexing first last

/-- The change from class indices to ordinary ranks and back preserves both
port statistics, including the reflected high color class. -/
theorem roundtrip_port_statistics {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (f : AlphaIndexing G a b) (v : V) :
    classIndex (f.toAlphaLabeling.toAlphaIndexing.vertex v) = classIndex (f.vertex v) ∧
    classDeficit (f.toAlphaLabeling.toAlphaIndexing.vertex v) = classDeficit (f.vertex v) := by
  let g : V ≃ (Fin a ⊕ Fin (a+b-1+1-a)) := f.toAlphaLabeling.indexVertex
  have h := f.toAlphaLabeling.indexVertex_rank v
  change (classRankEquiv a (a+b-1+1-a) (g v)).val =
    (classRankEquiv a b (f.vertex v)).val at h
  change classIndex (g v) = classIndex (f.vertex v) ∧
    classDeficit (g v) = classDeficit (f.vertex v)
  have hn := f.nonempty
  cases hx : f.vertex v <;> cases hy : g v
  all_goals rename_i i j
  all_goals have hi := i.isLt
  all_goals have hj := j.isLt
  all_goals simp only [hx,hy,classRank_inl,classRank_inr] at h
  all_goals simp only [classIndex,Sum.elim_inl,Sum.elim_inr,classDeficit]
  all_goals constructor <;> omega

/-- R4 stated entirely with ordinary alpha labelings of the actual spider. -/
theorem three_tip_alpha_order_iff_unit (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i) :
    (∃ m, ∃ F : AlphaLabeling (starPathGraph n) m,
      classIndex (F.toAlphaIndexing.vertex (tipRay n 0 0)) = 0 ∧
      classDeficit (F.toAlphaIndexing.vertex (tipRay n 1 0)) = 0) ↔ n 2 = 1 := by
  constructor
  · rintro ⟨m,F,hfirst,hlast⟩
    exact three_tip_alpha_order_requires_unit n hn F hfirst hlast
  · intro h
    obtain ⟨a,b,f,hfirst,hlast⟩ := (three_tip_extreme_iff_unit n hn).mpr h
    refine ⟨a+b-1,f.toAlphaLabeling,?_,?_⟩
    · exact (roundtrip_port_statistics f _).1.trans hfirst
    · exact (roundtrip_port_statistics f _).2.trans hlast

end ExactPath.TipGap
