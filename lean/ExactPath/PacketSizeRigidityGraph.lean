import ExactPath.BlockJoinInterval
import ExactPath.PacketSizeRigidity

namespace ExactPath
open IntervalPalette

/-- Noncrossing lengths of the actual supplied graceful core order. -/
def NoncrossingLength {W : Type*} {H : SimpleGraph W} {m : ℕ}
    (g : GracefulLabeling H m) (p d : ℕ) : Prop :=
  ∃ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val ∧
    edgeLength (fun x => (g.label x).val) e.val = d

/-- Upgrade the edgewise interval criterion to equality of the entire actual
noncrossing length set, including lengths outside the old palette. -/
theorem intervalJoin_noncrossing_set {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m : ℕ}
    (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W)
    (hgr : IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g p hp)) :
    ∃ t, t*(n+1) ≤ m ∧ ∀ d, NoncrossingLength g p d ↔ InPrefix (n+1) t d := by
  obtain ⟨t, ht, hc, _⟩ := (intervalJoin_graceful_iff f g p hp r w).mp hgr
  refine ⟨t, ht, fun d => ?_⟩
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [g.edge_length]
    exact (hc e).mp he
  · intro hd
    have hpos : 1 ≤ d := (by omega : 1 ≤ n+1).trans (prefix_lower hd)
    have hdm : d ≤ m := (prefix_le hd).trans ht
    let e := outerEdgeAt g d hpos hdm
    have he : (g.colors e).val+1 = d := outerEdgeAt_color g _ _ _
    refine ⟨e, (hc e).mpr ?_, ?_⟩
    · simpa only [he] using hd
    · rw [g.edge_length, he]

/-- Graph-level rigidity at a core whose actual noncrossing set has the mixed
palette form. The mixed-palette hypothesis is explicit: this theorem does not
silently identify an arbitrary graph with a previous packet insertion. -/
theorem intervalJoin_mixed_rigidity {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m k s : ℕ} {F : ℕ → Prop}
    (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hF : ∀ d, F d → 1 ≤ d ∧ d < k)
    (hmix : ∀ d, NoncrossingLength g p d ↔ MixedPalette F k s d)
    (hgr : IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g p hp)) :
    n+1 = k ∧ ∀ d, ¬F d := by
  obtain ⟨t, _, ht⟩ := intervalJoin_noncrossing_set f g p hp r w hgr
  exact mixed_prefix_rigid hk (by omega) hs hF (fun d => (hmix d).symm.trans (ht d))

/-- The one-retained-multiple decrease assertion for an actual next insertion. -/
theorem intervalJoin_mixed_single_decrease {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m k : ℕ} {F : ℕ → Prop}
    (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W)
    (hn : 1 ≤ n) (hdec : n+1 < k)
    (hmix : ∀ d, NoncrossingLength g p d ↔ MixedPalette F k 1 d)
    (hgr : IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g p hp)) :
    (n+1) ∣ k ∧ ∃ t, 2 ≤ t ∧ ∀ d, NoncrossingLength g p d ↔ InPrefix (n+1) t d := by
  obtain ⟨t, _, ht⟩ := intervalJoin_noncrossing_set f g p hp r w hgr
  obtain ⟨hd, htwo⟩ := mixed_single_prefix_decrease (by omega : 2 ≤ n+1) hdec
    (fun d => (hmix d).symm.trans (ht d))
  exact ⟨hd, t, htwo, ht⟩

end ExactPath
