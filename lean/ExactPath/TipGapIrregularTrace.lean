import ExactPath.TipGapIrregularSeven
import ExactPath.RegularGapInsertion

namespace ExactPath.TipGap.Finite
open RegularGap
universe u

/-- A finite history of actual successful one-vertex insertions, together with
an explicitly projected gap. Every step carries its literal new graceful order. -/
inductive InsertionGapTrace {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (f₀ : GracefulLabeling G n) (q₀ : ℕ) :
    {W : Type u} → {H : SimpleGraph W} → {m : ℕ} → GracefulLabeling H m → ℕ → Prop
  | refl : InsertionGapTrace f₀ q₀ f₀ q₀
  | step {W : Type u} {H : SimpleGraph W} {m : ℕ}
      (f : GracefulLabeling H m) (q h : ℕ) (hh : h≤m+1) (parent : W)
      (s : GracefulLabeling (⊥ : SimpleGraph (Fin 1)) 0)
      (F : GracefulLabeling (LeafGraph (⊥ : SimpleGraph (Fin 1)) H 0 parent) (0+m+1))
      (hF : F.label=intervalLabel s f h hh)
      (previous : InsertionGapTrace f₀ q₀ f (projectGap h q)) :
      InsertionGapTrace f₀ q₀ F q

theorem InsertionGapTrace.regular_pullback {V W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}
    {f₀ : GracefulLabeling G n} {f : GracefulLabeling H m} {q₀ q : ℕ}
    (trace : InsertionGapTrace f₀ q₀ f q) :
    Regular H (fun v => (f.label v).val) q → Regular G (fun v => (f₀.label v).val) q₀ := by
  induction trace with
  | refl => exact fun h => h
  | step f q h hh parent s F hF previous ih =>
    intro hq
    apply ih
    apply regular_projects s f h hh 0 parent F hF q
    change Regular _ (fun v => (intervalLabel s f h hh v).val) q
    simpa only [hF] using hq

/-- An originally irregular gap cannot be used by a later individually
successful insertion in any such history. This is a genuine induction over
actual insertion steps, rather than an assumed persistence invariant. -/
theorem irregular_gap_never_reopens {V W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}
    {f₀ : GracefulLabeling G n} {f : GracefulLabeling H m} {q₀ h : ℕ}
    (hirregular : ¬Regular G (fun v => (f₀.label v).val) q₀)
    (trace : InsertionGapTrace f₀ q₀ f h) (hh : h≤m+1) (parent : W)
    (s : GracefulLabeling (⊥ : SimpleGraph (Fin 1)) 0) :
    ¬IsGracefulOrder (LeafGraph (⊥ : SimpleGraph (Fin 1)) H 0 parent)
      (intervalLabel s f h hh) := by
  intro hsuccess
  obtain ⟨D,hD,hDm,hthreshold,_⟩ := (leaf_graceful_iff s f h hh 0 parent).mp hsuccess
  exact hirregular (trace.regular_pullback
    ((regular_iff_threshold f h).mpr ⟨D,hD,hDm,hthreshold⟩))

theorem seven_no_irregular_gap_reopening
    {f₀ : GracefulLabeling irregularSevenGraph 6} (hf₀ : f₀.label=Equiv.refl (Fin 7))
    (q₀ : ℕ) (hq₀ : q₀=4 ∨ q₀=5)
    {W : Type} {H : SimpleGraph W} {m : ℕ} {f : GracefulLabeling H m} {h : ℕ}
    (trace : InsertionGapTrace f₀ q₀ f h) (hh : h≤m+1) (parent : W)
    (s : GracefulLabeling (⊥ : SimpleGraph (Fin 1)) 0) :
    ¬IsGracefulOrder (LeafGraph (⊥ : SimpleGraph (Fin 1)) H 0 parent)
      (intervalLabel s f h hh) := by
  apply irregular_gap_never_reopens ?_ trace hh parent s
  rcases hq₀ with rfl | rfl
  · simpa only [hf₀,Equiv.refl_apply] using irregularSeven_gaps.1
  · simpa only [hf₀,Equiv.refl_apply] using irregularSeven_gaps.2

end ExactPath.TipGap.Finite
