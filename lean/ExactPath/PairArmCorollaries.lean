import ExactPath.BlockJoinInterval
import ExactPath.PacketSizeRigidity

namespace ExactPath
open IntervalPalette

/-- A unit edge crosses exactly the gap before its larger endpoint. -/
theorem unit_edge_crosses_iff {U : Type*} (f : U → ℕ) (p : ℕ) (x y : U)
    (hunit : Nat.dist (f x) (f y) = 1) :
    edgeCrossesGap f p s(x,y) ↔ p = max (f x) (f y) := by
  simp only [edgeCrossesGap_mk, Nat.dist] at *
  omega

/-- In an actual graceful interval join with a nontrivial packet, the old unit
edge must cross the insertion gap. -/
theorem intervalJoin_unit_crosses {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {n m : ℕ} (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (hn : 1 ≤ n) (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W)
    (hgr : IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g p hp))
    (e : H.edgeSet) (hu : edgeLength (fun x => (g.label x).val) e.val = 1) :
    edgeCrossesGap (fun x => (g.label x).val) p e.val := by
  obtain ⟨t, _, hc, _⟩ := (intervalJoin_graceful_iff_lengths f g p hp r w).mp hgr
  by_contra hnot
  have hlow := prefix_lower ((hc e).mp hnot)
  omega

/-- Hence the only possible insertion cut is the cut determined by the old unit
edge, not an arbitrary gap elsewhere in the order. -/
theorem intervalJoin_cut_forced {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {n m : ℕ} (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (hn : 1 ≤ n) (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W)
    (hgr : IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g p hp))
    (x y : W) (hxy : H.Adj x y)
    (hu : Nat.dist (g.label x).val (g.label y).val = 1) :
    p = max (g.label x).val (g.label y).val := by
  apply (unit_edge_crosses_iff (fun x => (g.label x).val) p x y hu).mp
  exact intervalJoin_unit_crosses f g hn p hp r w hgr ⟨s(x,y), hxy⟩ hu

/-- A nonempty positive-multiple prefix has minimum exactly its packet order. -/
theorem prefix_minimum {k t d : ℕ} (_hk : 0 < k) (hd : InPrefix k t d) :
    InPrefix k t k ∧ ∀ e, InPrefix k t e → k ≤ e := by
  obtain ⟨j, hj, hjt, _⟩ := hd
  exact ⟨⟨1, by omega, by omega, by simp⟩, fun _ he => prefix_lower he⟩

/-- Actual graph version of the forced-minimum assertion: if there is any old
noncrossing edge, one has length the packet order and no noncrossing edge is shorter. -/
theorem intervalJoin_noncrossing_minimum {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m : ℕ}
    (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W)
    (hgr : IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g p hp))
    (hne : ∃ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val) :
    (∃ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val ∧
      edgeLength (fun x => (g.label x).val) e.val = n+1) ∧
    ∀ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val →
      n+1 ≤ edgeLength (fun x => (g.label x).val) e.val := by
  obtain ⟨t, ht, hc, _⟩ := (intervalJoin_graceful_iff f g p hp r w).mp hgr
  obtain ⟨e, he⟩ := hne
  have hpre := (hc e).mp he
  have hm := prefix_minimum (by omega : 0 < n+1) hpre
  have hnm : n+1 ≤ m := (prefix_le hm.1).trans ht
  let e' := outerEdgeAt g (n+1) (by omega) hnm
  have he' : (g.colors e').val + 1 = n+1 := outerEdgeAt_color g _ _ _
  constructor
  · refine ⟨e', (hc e').mpr ?_, ?_⟩
    · simpa only [he'] using hm.1
    · rw [g.edge_length, he']
  · intro e he
    rw [g.edge_length]
    exact prefix_lower ((hc e).mp he)

end ExactPath
