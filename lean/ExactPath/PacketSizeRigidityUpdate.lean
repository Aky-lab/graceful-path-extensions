import ExactPath.PacketSizeRigidityGraph

namespace ExactPath
open IntervalPalette

/-- Any cut inside a packet preserves the old edges' crossing status. -/
theorem interval_packet_outer_crossing {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m : ℕ} (f : GracefulLabeling G n)
    (g : GracefulLabeling H m) (h : ℕ) (hh : h ≤ m+1)
    (q : ℕ) (hq : q ≤ n+1) (e : H.edgeSet) :
    edgeCrossesGap (fun x => (intervalLabel f g h hh x).val) (h+q) (e.val.map Sum.inr) ↔
      edgeCrossesGap (fun x => (g.label x).val) h e.val := by
  induction e.val using Sym2.inductionOn with
  | _ x y =>
    simp only [Sym2.map_mk, edgeCrossesGap_mk, intervalLabel_inr]
    split_ifs <;> omega

/-- Inner crossing status translates with the whole packet, without an alpha assumption. -/
theorem interval_packet_inner_crossing {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m : ℕ} (f : GracefulLabeling G n)
    (g : GracefulLabeling H m) (h : ℕ) (hh : h ≤ m+1)
    (q : ℕ) (e : G.edgeSet) :
    edgeCrossesGap (fun x => (intervalLabel f g h hh x).val) (h+q) (e.val.map Sum.inl) ↔
      edgeCrossesGap (fun x => (f.label x).val) q e.val := by
  induction e.val using Sym2.inductionOn with
  | _ x y => simp only [Sym2.map_mk, edgeCrossesGap_mk, intervalLabel_inl]; omega

/-- Inner noncrossing lengths lie strictly below the packet order. -/
theorem packet_noncrossing_bounds {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (q d : ℕ) (hd : NoncrossingLength f q d) :
    1 ≤ d ∧ d < n+1 := by
  obtain ⟨e, _, rfl⟩ := hd
  have := order_edgeLength_bounds f.label e
  omega

/-- The literal new noncrossing length set splits into the three actual edge classes. -/
theorem interval_packet_noncrossing_classes {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m : ℕ} (f : GracefulLabeling G n)
    (g : GracefulLabeling H m) (h : ℕ) (hh : h ≤ m+1)
    (q : ℕ) (hq : q ≤ n+1) (r : V) (w : W)
    (j : GracefulLabeling (bridgeGraph G H r w) (n+m+1))
    (hj : j.label = intervalLabel f g h hh) (d : ℕ) :
    NoncrossingLength j (h+q) d ↔
      NoncrossingLength f q d ∨ NoncrossingLength g h d ∨
        (¬edgeCrossesGap (fun x => (intervalLabel f g h hh x).val) (h+q)
          s(Sum.inl r, Sum.inr w) ∧ intervalBridgeLength f g h hh r w = d) := by
  constructor
  · rintro ⟨e, he, hd⟩
    rw [hj] at he hd
    obtain ⟨e, rfl⟩ := (bridgeEdge_bijective G H r w).2 e
    cases e with
    | inl e =>
      change ¬edgeCrossesGap _ _ (e.val.map Sum.inl) at he
      rw [interval_packet_inner_crossing] at he
      change edgeLength _ (e.val.map Sum.inl) = d at hd
      rw [interval_inner_length, ← f.edge_length] at hd
      exact Or.inl ⟨e, he, hd⟩
    | inr e =>
      cases e with
      | none => exact Or.inr (Or.inr ⟨he, hd⟩)
      | some e =>
        change ¬edgeCrossesGap _ _ (e.val.map Sum.inr) at he
        rw [interval_packet_outer_crossing f g h hh q hq] at he
        change edgeLength _ (e.val.map Sum.inr) = d at hd
        rw [interval_outer_length, if_neg he, Nat.add_zero, ← g.edge_length] at hd
        exact Or.inr (Or.inl ⟨e, he, hd⟩)
  · rintro (⟨e, he, hd⟩ | ⟨e, he, hd⟩ | ⟨he, hd⟩)
    · refine ⟨bridgeEdge G H r w (.inl e), ?_, ?_⟩
      · rw [hj]
        change ¬edgeCrossesGap _ _ (e.val.map Sum.inl)
        rwa [interval_packet_inner_crossing]
      · rw [hj]
        change edgeLength _ (e.val.map Sum.inl) = d
        rw [interval_inner_length, ← f.edge_length]
        exact hd
    · refine ⟨bridgeEdge G H r w (.inr (some e)), ?_, ?_⟩
      · rw [hj]
        change ¬edgeCrossesGap _ _ (e.val.map Sum.inr)
        rwa [interval_packet_outer_crossing f g h hh q hq]
      · rw [hj]
        change edgeLength _ (e.val.map Sum.inr) = d
        rw [interval_outer_length, if_neg he, Nat.add_zero, ← g.edge_length]
        exact hd
    · refine ⟨bridgeEdge G H r w (.inr none), ?_, ?_⟩ <;> rw [hj]
      · exact he
      · exact hd

private theorem prefix_succ_iff (k t d : ℕ) :
    InPrefix k (t+1) d ↔ InPrefix k t d ∨ d = (t+1)*k := by
  constructor
  · rintro ⟨a, ha, hat, hd⟩
    by_cases h : a ≤ t
    · exact Or.inl ⟨a, ha, h, hd⟩
    · have : a = t+1 := by omega
      exact Or.inr (by simpa [this] using hd)
  · rintro (⟨a, ha, hat, hd⟩ | rfl)
    · exact ⟨a, ha, by omega, hd⟩
    · exact ⟨t+1, by omega, le_rfl, rfl⟩

open scoped Classical in
/-- Full mixed-palette update for an arbitrary graceful packet. The new cut can
be any internal cut, in particular the packet's unique unit-edge gap. -/
theorem interval_packet_mixed_update {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m : ℕ} (f : GracefulLabeling G n)
    (g : GracefulLabeling H m) (h : ℕ) (hh : h ≤ m+1)
    (q : ℕ) (hq : q ≤ n+1) (r : V) (w : W)
    (j : GracefulLabeling (bridgeGraph G H r w) (n+m+1))
    (hj : j.label = intervalLabel f g h hh) (t : ℕ)
    (hc : ∀ d, NoncrossingLength g h d ↔ InPrefix (n+1) t d)
    (hb : intervalBridgeLength f g h hh r w = (t+1)*(n+1)) :
    let s := if edgeCrossesGap (fun x => (intervalLabel f g h hh x).val) (h+q)
      s(Sum.inl r, Sum.inr w) then t else t+1
    ∀ d, NoncrossingLength j (h+q) d ↔ MixedPalette (NoncrossingLength f q) (n+1) s d := by
  dsimp only
  intro d
  rw [interval_packet_noncrossing_classes f g h hh q hq r w j hj d, hc d, hb]
  unfold MixedPalette
  split_ifs with he
  · simp [he]
  · rw [prefix_succ_iff]
    simp only [he, not_false_eq_true, true_and]
    rw [eq_comm (a := (t+1)*(n+1))]

open scoped Classical in
/-- A previous actual graceful interval insertion supplies every premise of the
mixed-palette formula; the inner packet is arbitrary, not necessarily alpha. -/
theorem interval_packet_mixed_of_graceful {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n m : ℕ} (f : GracefulLabeling G n)
    (g : GracefulLabeling H m) (h : ℕ) (hh : h ≤ m+1)
    (q : ℕ) (hq : q ≤ n+1) (r : V) (w : W)
    (j : GracefulLabeling (bridgeGraph G H r w) (n+m+1))
    (hj : j.label = intervalLabel f g h hh) :
    ∃ t, t*(n+1) ≤ m ∧
      let s := if edgeCrossesGap (fun x => (j.label x).val) (h+q)
        s(Sum.inl r, Sum.inr w) then t else t+1
      (∀ d, NoncrossingLength j (h+q) d ↔
        MixedPalette (NoncrossingLength f q) (n+1) s d) ∧
      (∀ d, NoncrossingLength f q d → 1 ≤ d ∧ d < n+1) := by
  obtain ⟨t, ht, hc, hb⟩ :=
    (intervalJoin_graceful_iff f g h hh r w).mp ⟨j, hj⟩
  have hset : ∀ d, NoncrossingLength g h d ↔ InPrefix (n+1) t d := by
    intro d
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
  refine ⟨t, ht, ?_⟩
  dsimp only
  constructor
  · simpa only [hj] using interval_packet_mixed_update f g h hh q hq r w j hj t hset hb
  · exact fun d hd => packet_noncrossing_bounds f q d hd

open scoped Classical in
/-- End-to-end E4: after an actual arbitrary packet insertion, any actual next
interval insertion obeys both rigidity alternatives at the selected inner gap. -/
theorem successive_packet_size_rigidity {V W X : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X} {n m a : ℕ}
    (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (f' : GracefulLabeling K a) (hn : 1 ≤ n) (ha : 1 ≤ a)
    (h : ℕ) (hh : h ≤ m+1) (q : ℕ) (hq : q ≤ n+1) (r : V) (w : W)
    (j : GracefulLabeling (bridgeGraph G H r w) (n+m+1))
    (hj : j.label = intervalLabel f g h hh)
    (hp : h+q ≤ (n+m+1)+1) (r' : X) (w' : V ⊕ W)
    (hnext : IsGracefulOrder (bridgeGraph K (bridgeGraph G H r w) r' w')
      (intervalLabel f' j (h+q) hp)) :
    ∃ t, t*(n+1) ≤ m ∧
      let s := if edgeCrossesGap (fun x => (j.label x).val) (h+q)
        s(Sum.inl r, Sum.inr w) then t else t+1
      (2 ≤ s → a+1 = n+1 ∧ ∀ d, ¬NoncrossingLength f q d) ∧
      (s = 1 → a+1 < n+1 → (a+1) ∣ (n+1) ∧
        ∃ u, 2 ≤ u ∧ ∀ d, NoncrossingLength j (h+q) d ↔ InPrefix (a+1) u d) := by
  obtain ⟨t, ht, hm, hF⟩ := interval_packet_mixed_of_graceful f g h hh q hq r w j hj
  refine ⟨t, ht, ?_⟩
  dsimp only at hm ⊢
  constructor
  · intro hs
    exact intervalJoin_mixed_rigidity f' j (h+q) hp r' w' (by omega) ha hs hF hm hnext
  · intro hs hdec
    apply intervalJoin_mixed_single_decrease (F := NoncrossingLength f q) f' j (h+q) hp r' w' ha hdec _ hnext
    simpa only [hs] using hm

end ExactPath
