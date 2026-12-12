import ExactPath.BlockJoin

namespace ExactPath.RegularGap

/-- Equal graph cuts propagate agreement of their sides along any walk. -/
theorem gapSides_agree_of_walk {V : Type*} {G : SimpleGraph V}
    (f : V → ℕ) (p q : ℕ)
    (hc : ∀ e : G.edgeSet, edgeCrossesGap f p e.val ↔ edgeCrossesGap f q e.val)
    {u v : V} (w : G.Walk u v) (hu : f u < p ↔ f u < q) :
    f v < p ↔ f v < q := by
  induction w with
  | nil => exact hu
  | @cons a b c hab w ih =>
    apply ih
    have he := hc ⟨s(a,b), hab⟩
    simp only [edgeCrossesGap_mk] at he
    omega

/-- On a connected graph, positive bounded gap positions have distinct cutsets.
The terminal exterior gap is included; excluding zero removes the two empty-cut ambiguity. -/
theorem gap_eq_of_crossing_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hG : G.Connected) (label : V ≃ Fin (n + 1)) {p q : ℕ}
    (hp : 0 < p) (hp_bound : p ≤ n + 1) (hq : 0 < q) (hq_bound : q ≤ n + 1)
    (hc : ∀ e : G.edgeSet,
      edgeCrossesGap (fun v => (label v).val) p e.val ↔
      edgeCrossesGap (fun v => (label v).val) q e.val) : p = q := by
  let z : V := label.symm ⟨0, by omega⟩
  have hz : (label z).val = 0 := by simp [z]
  have hs (v : V) : (label v).val < p ↔ (label v).val < q := by
    obtain ⟨w⟩ := hG.preconnected z v
    exact gapSides_agree_of_walk _ p q hc w (by simpa [hz] using (iff_of_true hp hq))
  have hle : p ≤ q := by
    by_contra h
    have hqn : q < n + 1 := by omega
    have ht := hs (label.symm ⟨q, hqn⟩)
    simp only [Equiv.apply_symm_apply] at ht
    omega
  have hge : q ≤ p := by
    by_contra h
    have hpn : p < n + 1 := by omega
    have ht := hs (label.symm ⟨p, hpn⟩)
    simp only [Equiv.apply_symm_apply] at ht
    omega
  omega

end ExactPath.RegularGap
