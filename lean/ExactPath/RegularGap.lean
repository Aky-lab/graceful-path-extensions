import ExactPath.BlockJoinInterval

namespace ExactPath.RegularGap

universe u

/-- Open one slot, retaining the identity of every old vertex. -/
def openRank (h x : ℕ) : ℕ := if x < h then x else x + 1

/-- A regular gap is one for which opening a slot creates no old-edge collision. -/
def Regular {V : Type u} (G : SimpleGraph V) (label : V → ℕ) (h : ℕ) : Prop :=
  Function.Injective (fun e : G.edgeSet => edgeLength (fun x => openRank h (label x)) e.val)

/-- The actual cutset consists of the suffix starting at the missing length `D`. -/
def HasThreshold {V : Type u} (G : SimpleGraph V) (label : V → ℕ) (h D : ℕ) : Prop :=
  ∀ e : G.edgeSet, edgeCrossesGap label h e.val ↔ D ≤ edgeLength label e.val

open scoped Classical in
theorem opened_length {V : Type u} (label : V → ℕ) (h : ℕ) (e : Sym2 V) :
    edgeLength (fun x => openRank h (label x)) e =
      edgeLength label e + if edgeCrossesGap label h e then 1 else 0 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [edgeLength_mk, edgeCrossesGap_mk, openRank, Nat.dist]
    split_ifs <;> omega

private theorem prefix_one_iff {t d : ℕ} (hd : 1 ≤ d) :
    IntervalPalette.InPrefix 1 t d ↔ d ≤ t := by
  constructor
  · simpa using IntervalPalette.prefix_le (k := 1)
  · intro h; exact ⟨d, hd, h, by omega⟩

/-- The collision criterion is a theorem about all actual edges, not an assumed
Boolean pattern. Both exterior cuts are included (their threshold is `n+1`). -/
theorem regular_iff_threshold {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (h : ℕ) :
    Regular G (fun x => (f.label x).val) h ↔
      ∃ D, 1 ≤ D ∧ D ≤ n+1 ∧ HasThreshold G (fun x => (f.label x).val) h D := by
  classical
  have hlen (e : G.edgeSet) :
      edgeLength (fun x => openRank h (f.label x).val) e.val =
        IntervalPalette.shift 1 (outerCrossing f h) ((f.colors e).val+1) := by
    rw [opened_length, f.edge_length]
    simp only [IntervalPalette.shift, outerCrossing_color, decide_eq_true_eq]
    split <;> omega
  constructor
  · intro hi
    have hip : ∀ d, 1 ≤ d → d ≤ n → ∀ e, 1 ≤ e → e ≤ n →
        IntervalPalette.shift 1 (outerCrossing f h) d =
          IntervalPalette.shift 1 (outerCrossing f h) e → d = e := by
      intro d hd hdn e he hen heq
      have hx := hi (a₁ := outerEdgeAt f d hd hdn) (a₂ := outerEdgeAt f e he hen)
      have hh : outerEdgeAt f d hd hdn = outerEdgeAt f e he hen := by
        apply hx
        simpa only [hlen, outerEdgeAt_color] using heq
      have hc := congrArg (fun x => (f.colors x).val+1) hh
      simpa only [outerEdgeAt_color] using hc
    obtain ⟨t, ht, hp⟩ := IntervalPalette.noncrossing_prefix 1 n (outerCrossing f h)
      (by omega) (fun d hd _ => by unfold IntervalPalette.shift; split <;> omega) hip
    refine ⟨t+1, by omega, by omega, ?_⟩
    intro e
    have he := ((outer_prefix_iff f h 1 t).mp hp) e
    rw [prefix_one_iff (by omega)] at he
    change edgeCrossesGap (fun x => (f.label x).val) h e.val ↔ _
    rw [f.edge_length]
    exact ⟨fun h => by have := he.not.mp (not_not.mpr h); omega,
      fun h => by by_contra hn; have := he.mp hn; omega⟩
  · rintro ⟨D, hD, hDn, hs⟩
    have hp : ∀ d, 1 ≤ d → d ≤ n →
        (outerCrossing f h d = false ↔ IntervalPalette.InPrefix 1 (D-1) d) := by
      apply (outer_prefix_iff f h 1 (D-1)).mpr
      intro e
      rw [prefix_one_iff (by omega)]
      have he := hs e
      rw [f.edge_length] at he
      exact ⟨fun h => by have := he.not.mp h; omega,
        fun h => by intro hc; have := he.mp hc; omega⟩
    intro a b hab
    apply f.colors.injective
    apply Fin.ext
    dsimp only at hab
    rw [hlen, hlen] at hab
    have hh := IntervalPalette.shift_injective_of_prefix 1 n (D-1) (outerCrossing f h) hp
      (d := (f.colors a).val+1) (e := (f.colors b).val+1)
      (by omega) (by have := (f.colors a).isLt; omega)
      (by omega) (by have := (f.colors b).isLt; omega) hab
    omega

/-- The threshold of any given cut is unique within the complete graceful palette. -/
theorem threshold_unique {V : Type u} {G : SimpleGraph V} {n h A B : ℕ}
    (f : GracefulLabeling G n) (hA : 1 ≤ A) (hAn : A ≤ n+1)
    (hB : 1 ≤ B) (hBn : B ≤ n+1)
    (ha : HasThreshold G (fun x => (f.label x).val) h A)
    (hb : HasThreshold G (fun x => (f.label x).val) h B) : A = B := by
  rcases lt_trichotomy A B with hab | hab | hab
  · obtain ⟨e, he, _⟩ := f.unique_edge_length hA (show A ≤ n by omega)
    have hh := (ha e).symm.trans (hb e)
    rw [he] at hh
    omega
  · exact hab
  · obtain ⟨e, he, _⟩ := f.unique_edge_length hB (show B ≤ n by omega)
    have hh := (ha e).symm.trans (hb e)
    rw [he] at hh
    omega

/-- The first insertion shifts lengths by the strictly increasing skip map. -/
def skipLength (D d : ℕ) : ℕ := if D ≤ d then d+1 else d

theorem skipLength_strictMono (D : ℕ) : StrictMono (skipLength D) := by
  intro a b hab
  dsimp [skipLength]
  split_ifs <;> omega

/-- Delete the newly inserted rank to project a gap to its predecessor. -/
def projectGap (h q : ℕ) : ℕ := if q ≤ h then q else q-1

/-- Restricting the literal cut to old vertex identities is exactly gap projection. -/
theorem crossing_project {V : Type u} (label : V → ℕ) (h q : ℕ) (e : Sym2 V) :
    edgeCrossesGap (fun x => openRank h (label x)) q e ↔
      edgeCrossesGap label (projectGap h q) e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [edgeCrossesGap_mk, openRank, projectGap]
    split_ifs <;> omega

/-- Pull a suffix threshold back through the skipped length. -/
def projectThreshold (D A : ℕ) : ℕ := if A ≤ D then A else A-1

theorem skipLength_ge_iff (D A d : ℕ) :
    A ≤ skipLength D d ↔ projectThreshold D A ≤ d := by
  dsimp [skipLength, projectThreshold]
  split_ifs <;> omega

/-- The suffix threshold is literally the unique missing old-edge length after
opening the slot: every other length occurs on an identified original edge. -/
theorem opened_palette {V : Type u} {G : SimpleGraph V} {n h D d : ℕ}
    (f : GracefulLabeling G n) (hD : 1 ≤ D) (hDn : D ≤ n+1)
    (hc : HasThreshold G (fun x => (f.label x).val) h D) :
    (∃ e : G.edgeSet, edgeLength (fun x => openRank h (f.label x).val) e.val = d) ↔
      1 ≤ d ∧ d ≤ n+1 ∧ d ≠ D := by
  classical
  have heq (e : G.edgeSet) :
      edgeLength (fun x => openRank h (f.label x).val) e.val =
        skipLength D (edgeLength (fun x => (f.label x).val) e.val) := by
    rw [opened_length]
    simp only [skipLength, hc e]
    split <;> omega
  constructor
  · rintro ⟨e, he⟩
    rw [heq] at he
    have hb := order_edgeLength_bounds f.label e
    dsimp [skipLength] at he
    split_ifs at he <;> omega
  · rintro ⟨hd, hdn, hne⟩
    by_cases hlo : d < D
    · obtain ⟨e, he, _⟩ := f.unique_edge_length hd (show d ≤ n by omega)
      refine ⟨e, ?_⟩
      rw [heq, he]
      simp [skipLength, show ¬D ≤ d by omega]
    · obtain ⟨e, he, _⟩ := f.unique_edge_length (d := d-1) (by omega) (by omega)
      refine ⟨e, ?_⟩
      rw [heq, he]
      dsimp [skipLength]
      split_ifs <;> omega

end ExactPath.RegularGap
