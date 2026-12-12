import ExactPath.RestrictedJoinExtreme

namespace ExactPath
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- Reflection preserves the actual insertion geometry, reversing both piece orders. -/
theorem intervalLabel_complement (f : GracefulLabeling G n) (g : AlphaLabeling H m) :
    (intervalLabel f g.toGracefulLabeling g.cut g.cut_le).trans Fin.revPerm =
      intervalLabel f.complement g.complement.toGracefulLabeling
        g.complement.cut g.complement.cut_le := by
  ext x
  simp only [Equiv.trans_apply, rev_value]
  cases x with
  | inl x =>
    simp only [intervalLabel_inl, AlphaLabeling.complement, GracefulLabeling.complement, Equiv.trans_apply, rev_value]
    change (n+m+1) - (g.cut+(f.label x).val) =
      (m+1-g.cut) + (n-(f.label x).val)
    have := (f.label x).isLt
    have := g.cut_le
    omega
  | inr x =>
    simp only [intervalLabel_inr, AlphaLabeling.complement, GracefulLabeling.complement, Equiv.trans_apply, rev_value]
    change (n+m+1) - (if (g.label x).val < g.cut then (g.label x).val else
      (g.label x).val+(n+1)) =
      if m-(g.label x).val < m+1-g.cut then m-(g.label x).val else m-(g.label x).val+(n+1)
    have := (g.label x).isLt
    have := g.cut_le
    split <;> split <;> omega

namespace AlphaLabeling.Arms

def take {c : V} {j k : ℕ} (A : AlphaLabeling.Arms G c k) (h : j ≤ k) :
    AlphaLabeling.Arms G c j where
  middle i := A.middle (i.castLE h)
  tip i := A.tip (i.castLE h)
  spoke i := A.spoke (i.castLE h)
  outer i := A.outer (i.castLE h)
  tips_injective := A.tips_injective.comp (Fin.castLE_injective h)
  tip_ne_center i := A.tip_ne_center (i.castLE h)

theorem order_bound {c : V} {j : ℕ} (A : AlphaLabeling.Arms G c j)
    (f : GracefulLabeling G n) : j ≤ n+1 := by
  have := Fintype.card_le_of_injective (fun i => f.label (A.tip i))
    (f.label.injective.comp A.tips_injective)
  simpa using this

end AlphaLabeling.Arms
end ExactPath
