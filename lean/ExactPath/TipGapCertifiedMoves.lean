import ExactPath.TipGapLiteralExtension

namespace ExactPath.TipGap.Finite

theorem MoveCertificate.literal_union {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (w : MoveCertificate n) (hw : w.Valid p r) :
    HasSequential (codeGraph p) r ∨ HasAdjacent (codeGraph p) r := by
  have hs := w.sound hp r hw
  cases hb : w.sequential
  · simp [hb] at hs
    exact Or.inr (hs.literal hp r)
  · simp [hb] at hs
    exact Or.inl (hs.literal hp r)

theorem MoveCertificate.literal_sequential {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (w : MoveCertificate n) (hw : w.Valid p r) (hm : w.sequential=true) :
    HasSequential (codeGraph p) r := by
  have hs := w.sound hp r hw
  simp [hm] at hs
  exact hs.literal hp r

end ExactPath.TipGap.Finite
