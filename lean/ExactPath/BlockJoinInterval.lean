import ExactPath.BlockJoinIntervalPalette

namespace ExactPath

universe u v

/-- Gracefulness of this supplied vertex order, not existence of some unrelated order. -/
def IsGracefulOrder {V : Type u} (G : SimpleGraph V) {N : ℕ}
    (label : V ≃ Fin (N+1)) : Prop :=
  ∃ f : GracefulLabeling G N, f.label = label

/-- Each actual edge has a nonzero length within the literal vertex palette. -/
theorem order_edgeLength_bounds {V : Type u} {G : SimpleGraph V} {N : ℕ}
    (label : V ≃ Fin (N+1)) (e : G.edgeSet) :
    1 ≤ edgeLength (fun x => (label x).val) e.val ∧
      edgeLength (fun x => (label x).val) e.val ≤ N := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx := (label x).isLt
    have hy := (label y).isLt
    have hne : (label x).val ≠ (label y).val := by
      intro h
      have heq := label.injective (Fin.ext h)
      have hadj : G.Adj x y := he
      exact hadj.ne heq
    simp only [edgeLength_mk, Nat.dist]
    omega

/-- On a graph with the exact tree edge count, collision-free lengths determine
an explicit color equivalence for the supplied vertex order. -/
theorem isGracefulOrder_iff_length_injective {V : Type u} {G : SimpleGraph V} {N : ℕ}
    (label : V ≃ Fin (N+1)) (hcard : Nat.card G.edgeSet = N) :
    IsGracefulOrder G label ↔
      Function.Injective (fun e : G.edgeSet => edgeLength (fun x => (label x).val) e.val) := by
  constructor
  · rintro ⟨f, rfl⟩ a b hab
    apply f.colors.injective
    apply Fin.ext
    change edgeLength (fun x => (f.label x).val) a.val =
      edgeLength (fun x => (f.label x).val) b.val at hab
    rw [f.edge_length, f.edge_length] at hab
    omega
  · intro hi
    classical
    letI : Fintype V := Fintype.ofEquiv (Fin (N+1)) label.symm
    letI : Fintype G.edgeSet := Fintype.ofFinite _
    let c : G.edgeSet → Fin N := fun e =>
      ⟨edgeLength (fun x => (label x).val) e.val - 1, by
        have := order_edgeLength_bounds label e
        omega⟩
    have hc : Function.Injective c := by
      intro a b hab
      apply hi
      have h := congrArg Fin.val hab
      have ha := order_edgeLength_bounds label a
      have hb := order_edgeLength_bounds label b
      dsimp [c] at h
      change edgeLength (fun x => (label x).val) a.val =
        edgeLength (fun x => (label x).val) b.val
      omega
    have hb : Function.Bijective c := by
      apply (Fintype.bijective_iff_injective_and_card c).mpr
      refine ⟨hc, ?_⟩
      simpa [Nat.card_eq_fintype_card] using hcard
    refine ⟨{ label := label, colors := Equiv.ofBijective c hb, edge_length := ?_ }, rfl⟩
    intro e
    change edgeLength (fun x => (label x).val) e.val =
      edgeLength (fun x => (label x).val) e.val - 1 + 1
    have := order_edgeLength_bounds label e
    omega

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- The unique outer edge of old length `d`, when `d` is in its palette. -/
noncomputable def outerEdgeAt (g : GracefulLabeling H m) (d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    H.edgeSet := g.colors.symm ⟨d-1, by omega⟩

@[simp] theorem outerEdgeAt_color (g : GracefulLabeling H m) (d : ℕ)
    (hd : 1 ≤ d) (hdm : d ≤ m) :
    (g.colors (outerEdgeAt g d hd hdm)).val + 1 = d := by
  simp only [outerEdgeAt, Equiv.apply_symm_apply]
  omega

@[simp] theorem outerEdgeAt_at_color (g : GracefulLabeling H m) (e : H.edgeSet)
    (hd : 1 ≤ (g.colors e).val+1) (hdm : (g.colors e).val+1 ≤ m) :
    outerEdgeAt g ((g.colors e).val+1) hd hdm = e := by
  unfold outerEdgeAt
  have hf : (⟨(g.colors e).val+1-1, by omega⟩ : Fin m) = g.colors e := by
    apply Fin.ext
    change (g.colors e).val+1-1 = (g.colors e).val
    omega
  rw [hf, Equiv.symm_apply_apply]

/-- Actual crossing status of the unique old edge of each color. Outside the old
palette the arbitrary value false is irrelevant to all theorems. -/
noncomputable def outerCrossing (g : GracefulLabeling H m) (p d : ℕ) : Bool := by
  classical
  exact if h : 1 ≤ d ∧ d ≤ m then
    decide (edgeCrossesGap (fun x => (g.label x).val) p (outerEdgeAt g d h.1 h.2).val)
  else false

open scoped Classical in
@[simp] theorem outerCrossing_color (g : GracefulLabeling H m) (p : ℕ) (e : H.edgeSet) :
    outerCrossing g p ((g.colors e).val+1) =
      decide (edgeCrossesGap (fun x => (g.label x).val) p e.val) := by
  classical
  unfold outerCrossing
  rw [dif_pos (show 1 ≤ (g.colors e).val+1 ∧ (g.colors e).val+1 ≤ m from
    ⟨by omega, by have := (g.colors e).isLt; omega⟩)]
  rw [outerEdgeAt_at_color]

/-- The actual chosen bridge length after interval insertion. -/
noncomputable def intervalBridgeLength (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W) : ℕ :=
  Nat.dist (intervalLabel f g p hp (.inl r)).val (intervalLabel f g p hp (.inr w)).val

 theorem interval_inner_length (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (e : G.edgeSet) :
    edgeLength (fun x => (intervalLabel f g p hp x).val) (e.val.map Sum.inl) =
      (f.colors e).val+1 := by
  rw [edgeLength_map]
  have ht : edgeLength (fun x => p+(f.label x).val) e.val =
      edgeLength (fun x => (f.label x).val) e.val := by
    induction e.val using Sym2.inductionOn with
    | _ x y => simp only [edgeLength_mk, Nat.dist]; omega
  exact ht.trans (f.edge_length e)

/-- Edge classes agree exactly with the arithmetic palette; no edge is discarded. -/
theorem interval_length_bridgeEdge (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W) (e : G.edgeSet ⊕ Option H.edgeSet) :
    edgeLength (fun x => (intervalLabel f g p hp x).val) (bridgeEdge G H r w e).val =
      intervalTagLength (outerCrossing g p) (intervalBridgeLength f g p hp r w)
        ((f.colors.sumCongr (Equiv.optionCongr g.colors)) e) := by
  classical
  cases e with
  | inl e => exact interval_inner_length f g p hp e
  | inr e =>
    cases e with
    | none => rfl
    | some e =>
      change edgeLength (fun x => (intervalLabel f g p hp x).val) (e.val.map Sum.inr) =
        IntervalPalette.shift (n+1) (outerCrossing g p) ((g.colors e).val+1)
      rw [interval_outer_length]
      simp only [IntervalPalette.shift, outerCrossing_color, decide_eq_true_eq]
      split <;> omega

 theorem bridgeGraph_card_edges (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (r : V) (w : W) : Nat.card (bridgeGraph G H r w).edgeSet = n+m+1 := by
  letI : Fintype G.edgeSet := Fintype.ofEquiv (Fin n) f.colors.symm
  letI : Fintype H.edgeSet := Fintype.ofEquiv (Fin m) g.colors.symm
  have he := Nat.card_congr (bridgeEdgeEquiv G H r w)
  have hG := Nat.card_congr f.colors
  have hH := Nat.card_congr g.colors
  rw [Nat.card_sum, Finite.card_option] at he
  simp only [Nat.card_fin] at hG hH
  omega

/-- Injectivity transfers through both explicit edge-identity equivalences. -/
theorem interval_length_injective_iff (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W) :
    Function.Injective (fun e : (bridgeGraph G H r w).edgeSet =>
      edgeLength (fun x => (intervalLabel f g p hp x).val) e.val) ↔
    Function.Injective (@intervalTagLength n m (outerCrossing g p)
      (intervalBridgeLength f g p hp r w)) := by
  let c := f.colors.sumCongr (Equiv.optionCongr g.colors)
  constructor
  · intro hi a b hab
    apply c.symm.injective
    apply (bridgeEdgeEquiv G H r w).injective
    apply hi
    change edgeLength (fun x => (intervalLabel f g p hp x).val)
        (bridgeEdge G H r w (c.symm a)).val =
      edgeLength (fun x => (intervalLabel f g p hp x).val)
        (bridgeEdge G H r w (c.symm b)).val
    rw [interval_length_bridgeEdge, interval_length_bridgeEdge]
    change intervalTagLength (outerCrossing g p) (intervalBridgeLength f g p hp r w)
        (c (c.symm a)) =
      intervalTagLength (outerCrossing g p) (intervalBridgeLength f g p hp r w) (c (c.symm b))
    simpa only [Equiv.apply_symm_apply] using hab
  · intro hi a b hab
    obtain ⟨a, rfl⟩ := (bridgeEdge_bijective G H r w).2 a
    obtain ⟨b, rfl⟩ := (bridgeEdge_bijective G H r w).2 b
    apply congrArg (bridgeEdge G H r w)
    apply c.injective
    apply hi
    exact (interval_length_bridgeEdge f g p hp r w a).symm.trans
      (hab.trans (interval_length_bridgeEdge f g p hp r w b))

/-- Crossings indexed by old colors are equivalent to crossings of the actual old edges. -/
theorem outer_prefix_iff (g : GracefulLabeling H m) (p k t : ℕ) :
    (∀ d, 1 ≤ d → d ≤ m →
      (outerCrossing g p d = false ↔ IntervalPalette.InPrefix k t d)) ↔
    (∀ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val ↔
      IntervalPalette.InPrefix k t ((g.colors e).val+1)) := by
  classical
  constructor
  · intro h e
    have he := h ((g.colors e).val+1) (by omega) (by have := (g.colors e).isLt; omega)
    simpa only [outerCrossing_color, decide_eq_false_iff_not] using he
  · intro h d hd hdm
    let e := outerEdgeAt g d hd hdm
    have he := h e
    have hc : (g.colors e).val+1 = d := outerEdgeAt_color g d hd hdm
    have hb := outerCrossing_color g p e
    rw [hc] at hb he
    rw [hb]
    simpa only [decide_eq_false_iff_not] using he

/-- Exact arbitrary-cut joining criterion for this literal interval vertex order.
The old noncrossing differences must be precisely the initial positive multiples of
`n+1`, and the selected joining edge must occupy the sole missing difference. -/
theorem intervalJoin_graceful_iff (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W) :
    IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g p hp) ↔
    ∃ t, t*(n+1) ≤ m ∧
      (∀ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val ↔
        IntervalPalette.InPrefix (n+1) t ((g.colors e).val+1)) ∧
      intervalBridgeLength f g p hp r w = (t+1)*(n+1) := by
  have hb := order_edgeLength_bounds (intervalLabel f g p hp)
    (bridgeEdge G H r w (.inr none))
  change 1 ≤ intervalBridgeLength f g p hp r w ∧
    intervalBridgeLength f g p hp r w ≤ n+m+1 at hb
  rw [isGracefulOrder_iff_length_injective _ (bridgeGraph_card_edges f g r w),
    interval_length_injective_iff, intervalTagLength_injective_iff _ hb.1 hb.2]
  constructor
  · rintro ⟨t, ht, hc, hb⟩
    exact ⟨t, ht, (outer_prefix_iff g p (n+1) t).mp hc, hb⟩
  · rintro ⟨t, ht, hc, hb⟩
    exact ⟨t, ht, (outer_prefix_iff g p (n+1) t).mpr hc, hb⟩

/-- The same criterion expressed using old edge differences rather than edge color IDs. -/
theorem intervalJoin_graceful_iff_lengths (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W) :
    IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g p hp) ↔
    ∃ t, t*(n+1) ≤ m ∧
      (∀ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val ↔
        IntervalPalette.InPrefix (n+1) t (edgeLength (fun x => (g.label x).val) e.val)) ∧
      intervalBridgeLength f g p hp r w = (t+1)*(n+1) := by
  simpa only [g.edge_length] using intervalJoin_graceful_iff f g p hp r w

/-- Construct an actual graceful labeling from the exact interval criterion. -/
noncomputable def GracefulLabeling.intervalJoin (f : GracefulLabeling G n)
    (g : GracefulLabeling H m) (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W)
    (t : ℕ) (ht : t*(n+1) ≤ m)
    (hc : ∀ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val ↔
      IntervalPalette.InPrefix (n+1) t ((g.colors e).val+1))
    (hb : intervalBridgeLength f g p hp r w = (t+1)*(n+1)) :
    GracefulLabeling (bridgeGraph G H r w) (n+m+1) :=
  ((intervalJoin_graceful_iff f g p hp r w).mpr ⟨t, ht, hc, hb⟩).choose

/-- The constructed labeling retains exactly the supplied interval vertex order. -/
@[simp] theorem GracefulLabeling.intervalJoin_label (f : GracefulLabeling G n)
    (g : GracefulLabeling H m) (p : ℕ) (hp : p ≤ m+1) (r : V) (w : W)
    (t : ℕ) (ht : t*(n+1) ≤ m)
    (hc : ∀ e : H.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) p e.val ↔
      IntervalPalette.InPrefix (n+1) t ((g.colors e).val+1))
    (hb : intervalBridgeLength f g p hp r w = (t+1)*(n+1)) :
    (f.intervalJoin g p hp r w t ht hc hb).label = intervalLabel f g p hp :=
  ((intervalJoin_graceful_iff f g p hp r w).mpr ⟨t, ht, hc, hb⟩).choose_spec

/-- A singleton inserted at the left exterior gap can join the old maximum.
All old edges are noncrossing, including when the old graph is itself a singleton. -/
theorem intervalJoin_left_exterior (f : GracefulLabeling G 0) (g : GracefulLabeling H m)
    (r : V) (w : W) (hw : (g.label w).val = m) :
    IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g 0 (by omega)) := by
  apply (intervalJoin_graceful_iff f g 0 (by omega) r w).mpr
  refine ⟨m, by omega, ?_, ?_⟩
  · intro e
    have hnc : ¬edgeCrossesGap (fun x => (g.label x).val) 0 e.val := by
      induction e.val using Sym2.inductionOn with
      | _ x y => simp
    refine ⟨fun _ => ?_, fun _ => hnc⟩
    exact ⟨(g.colors e).val+1, by omega, by have := (g.colors e).isLt; omega, by omega⟩
  · simp [intervalBridgeLength, hw, Nat.dist]

/-- A singleton inserted at the right exterior gap can join the old minimum. -/
theorem intervalJoin_right_exterior (f : GracefulLabeling G 0) (g : GracefulLabeling H m)
    (r : V) (w : W) (hw : (g.label w).val = 0) :
    IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g (m+1) le_rfl) := by
  apply (intervalJoin_graceful_iff f g (m+1) le_rfl r w).mpr
  refine ⟨m, by omega, ?_, ?_⟩
  · intro e
    have hnc : ¬edgeCrossesGap (fun x => (g.label x).val) (m+1) e.val := by
      induction e.val using Sym2.inductionOn with
      | _ x y =>
        simp only [edgeCrossesGap_mk]
        have := (g.label x).isLt
        have := (g.label y).isLt
        omega
    refine ⟨fun _ => ?_, fun _ => hnc⟩
    exact ⟨(g.colors e).val+1, by omega, by have := (g.colors e).isLt; omega, by omega⟩
  · simp [intervalBridgeLength, hw, Nat.dist]

end ExactPath
