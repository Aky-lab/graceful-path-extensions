import ExactPath.EvenInsertionPalette
import ExactPath.PathOrdersGraph
import ExactPath.EulerStateCircuitAlpha

/-!
# Actual insertion of an even pendant path

The existing core can have a nonzero prefix of noncrossing differences. The
one-step iff is about the literal interval order of an actual bridge graph.
`Core.Insertion` assumes only an actual alpha path and a graceful joined order;
its admissible window, state update, and resulting prefix are then proved.
-/
namespace ExactPath.EvenInsertion
universe u

def adjusted (h r : ℕ) : ℤ :=
  if r < h then (r : ℤ) else 2 * (h : ℤ) - 1 - r

def state (b h t : ℕ) : ℤ := (h : ℤ) - ((t : ℤ) + 1) * (2 * (b : ℤ))

/-- Every rank is possible at the first vertex of an actual even alpha path. -/
theorem exists_path (b q : ℕ) (hb : 0 < b) (hq : q < 2*b) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1),
      f.cut = b ∧ (f.label (pathFirst (by omega))).val = q ∧
      (f.label (pathLast (by omega))).val = if q < b then b+q else q-b := by
  by_cases hqb : q < b
  · obtain ⟨f, hc, hf, hl⟩ := exists_even_alpha_labeling_path b q hqb
    exact ⟨f, hc, hf, by simpa [hqb] using hl⟩
  · have he : 2*b-1-q < b := by omega
    obtain ⟨f, hc, hf, hl⟩ := exists_even_alpha_labeling_path b (2*b-1-q) he
    refine ⟨f.complement, ?_, ?_, ?_⟩
    · change 2*b-1+1-f.cut=b
      omega
    · change (Fin.revPerm (f.label (pathFirst _))).val=q
      rw [rev_value, hf]
      omega
    · change (Fin.revPerm (f.label (pathLast _))).val = _
      rw [rev_value, hl, if_neg hqb]
      omega

def shifted (b h r : ℕ) : ℕ := if r < h then r else r+2*b

@[simp] theorem adjusted_shifted (b h r : ℕ) :
    adjusted (h+b) (shifted b h r) = adjusted h r := by
  unfold adjusted shifted
  split_ifs <;> push_cast <;> omega

@[simp] theorem shifted_low_iff (b h r : ℕ) : shifted b h r < h+b ↔ r<h := by
  unfold shifted
  split_ifs <;> omega

def firstRank (b h r : ℕ) (z : ℤ) : ℕ :=
  if r<h then z.toNat else 2*b-1-z.toNat

lemma firstRank_lt {b h r : ℕ} {z : ℤ} (_hb : 0<b)
    (hz : 0≤z ∧ z<2*(b:ℤ)) : firstRank b h r z < 2*b := by
  unfold firstRank
  split_ifs <;> omega

lemma bridge_eq {V : Type u} {G : SimpleGraph V} {m b h t : ℕ}
    (g : GracefulLabeling G m) (hp : h≤m+1) (w : V) (hb : 0<b)
    (f : GracefulLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1))
    (hz : 0 ≤ adjusted h (g.label w).val-state b h t ∧
      adjusted h (g.label w).val-state b h t < 2*(b:ℤ))
    (hf : (f.label (pathFirst (by omega))).val =
      firstRank b h (g.label w).val (adjusted h (g.label w).val-state b h t)) :
    intervalBridgeLength f g h hp (pathFirst (by omega)) w = (t+1)*(2*b) := by
  unfold intervalBridgeLength
  rw [intervalLabel_inl, intervalLabel_inr, hf]
  have hsize : 2*b-1+1=2*b := by omega
  rw [hsize]
  have hmul : (((t+1)*(2*b) : ℕ):ℤ) = ((t:ℤ)+1)*(2*(b:ℤ)) := by push_cast; ring
  unfold firstRank adjusted state at *
  split_ifs at * <;> simp only [Nat.dist] <;> omega

lemma admissible_of_bridge_eq {V : Type u} {G : SimpleGraph V} {m b h t : ℕ}
    (g : GracefulLabeling G m) (hp : h≤m+1) (w : V) (hb : 0<b)
    (f : GracefulLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1))
    (he : intervalBridgeLength f g h hp (pathFirst (by omega)) w = (t+1)*(2*b)) :
    0 ≤ adjusted h (g.label w).val-state b h t ∧
      adjusted h (g.label w).val-state b h t < 2*(b:ℤ) := by
  have hq := (f.label (pathFirst (show 0<2*b by omega))).isLt
  unfold intervalBridgeLength at he
  rw [intervalLabel_inl, intervalLabel_inr] at he
  have hsize : 2*b-1+1=2*b := by omega
  simp only [hsize] at he hq
  have hmul : (((t+1)*(2*b) : ℕ):ℤ) = ((t:ℤ)+1)*(2*(b:ℤ)) := by push_cast; ring
  unfold adjusted state
  split_ifs at * <;> simp only [Nat.dist] at he <;> omega

lemma prefix_unique {V : Type u} {G : SimpleGraph V} {m M t s : ℕ}
    (g : GracefulLabeling G m) (hM : 0<M) (ht : t*M≤m) (hs : s*M≤m)
    (he : ∀ e : G.edgeSet, IntervalPalette.InPrefix M t ((g.colors e).val+1) ↔
      IntervalPalette.InPrefix M s ((g.colors e).val+1)) : t=s := by
  suffices h : ∀ a c : ℕ, a*M≤m → c*M≤m →
      (∀ e : G.edgeSet, IntervalPalette.InPrefix M a ((g.colors e).val+1) →
        IntervalPalette.InPrefix M c ((g.colors e).val+1)) → a≤c by
    exact Nat.le_antisymm (h t s ht hs (fun e => (he e).mp))
      (h s t hs ht (fun e => (he e).mpr))
  intro a c ha _ hac
  by_contra hnot
  have hd : 1≤a*M := by nlinarith
  let e := outerEdgeAt g (a*M) hd ha
  have hc : (g.colors e).val+1 = a*M := outerEdgeAt_color g _ hd ha
  have hi : IntervalPalette.InPrefix M a ((g.colors e).val+1) := by
    rw [hc]
    exact ⟨a, by omega, le_rfl, rfl⟩
  have hh := IntervalPalette.prefix_le (hac e hi)
  rw [hc] at hh
  nlinarith

/-- Exact one-step criterion on actual graphs and the literal insertion order. -/
theorem exists_graceful_insertion_iff {V : Type u} {G : SimpleGraph V} {m b h t : ℕ}
    (g : GracefulLabeling G m) (hp : h≤m+1) (w : V) (hb : 0<b)
    (ht : t*(2*b)≤m)
    (hc : ∀ e : G.edgeSet, ¬edgeCrossesGap (fun x => (g.label x).val) h e.val ↔
      IntervalPalette.InPrefix (2*b) t ((g.colors e).val+1)) :
    (∃ f : AlphaLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1),
      f.cut=b ∧ IsGracefulOrder
        (bridgeGraph (SimpleGraph.pathGraph (2*b)) G (pathFirst (by omega)) w)
        (intervalLabel f.toGracefulLabeling g h hp)) ↔
    (0 ≤ adjusted h (g.label w).val-state b h t ∧
      adjusted h (g.label w).val-state b h t < 2*(b:ℤ)) := by
  have hsize : 2*b-1+1=2*b := by omega
  constructor
  · rintro ⟨f, _, hjoin⟩
    obtain ⟨s, hs, hs', he⟩ := (intervalJoin_graceful_iff _ _ _ _ _ _).mp hjoin
    rw [hsize] at hs hs' he
    have hst : s=t := prefix_unique g (by omega) hs ht
      (fun e => (hs' e).symm.trans (hc e))
    subst s
    exact admissible_of_bridge_eq g hp w hb f.toGracefulLabeling he
  · intro hz
    obtain ⟨f, hfcut, hfirst, _⟩ := exists_path b
      (firstRank b h (g.label w).val (adjusted h (g.label w).val-state b h t)) hb
      (firstRank_lt hb hz)
    refine ⟨f, hfcut, (intervalJoin_graceful_iff _ _ _ _ _ _).mpr ?_⟩
    rw [hsize]
    exact ⟨t, ht, hc, bridge_eq g hp w hb f.toGracefulLabeling hz hfirst⟩

/-- Inserting the actual path preserves trees. -/
theorem insertion_isTree {V : Type u} {G : SimpleGraph V} {b : ℕ}
    (hb : 0<b) (hG : G.IsTree) (w : V) :
    (bridgeGraph (SimpleGraph.pathGraph (2*b)) G (pathFirst (by omega)) w).IsTree :=
  bridgeGraph_isTree _ _ _ _ (pathGraph_isTree _ (by omega)) hG


/-- The bridge is noncrossing exactly for the lower half of the usable window. -/
lemma bridge_noncross_iff {V : Type u} {G : SimpleGraph V} {m b h t : ℕ}
    (g : GracefulLabeling G m) (hp : h≤m+1) (w : V) (hb : 0<b)
    (f : GracefulLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1))
    (hz : 0 ≤ adjusted h (g.label w).val-state b h t ∧
      adjusted h (g.label w).val-state b h t < 2*(b:ℤ))
    (hf : (f.label (pathFirst (by omega))).val =
      firstRank b h (g.label w).val (adjusted h (g.label w).val-state b h t)) :
    (¬edgeCrossesGap (fun x => (intervalLabel f g h hp x).val) (h+b)
      s(Sum.inl (pathFirst (by omega)), Sum.inr w)) ↔
      adjusted h (g.label w).val-state b h t < (b:ℤ) := by
  simp only [edgeCrossesGap_mk, intervalLabel_inl, intervalLabel_inr, hf]
  have hsize : 2*b-1+1=2*b := by omega
  rw [hsize]
  unfold firstRank adjusted state at *
  split_ifs at * <;> omega

/-- A successful actual bridge forces the selected endpoint rank. -/
lemma firstRank_of_bridge_eq {V : Type u} {G : SimpleGraph V} {m b h t : ℕ}
    (g : GracefulLabeling G m) (hp : h≤m+1) (w : V) (hb : 0<b)
    (f : GracefulLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1))
    (he : intervalBridgeLength f g h hp (pathFirst (by omega)) w = (t+1)*(2*b)) :
    (f.label (pathFirst (by omega))).val =
      firstRank b h (g.label w).val (adjusted h (g.label w).val-state b h t) := by
  have hq := (f.label (pathFirst (show 0<2*b by omega))).isLt
  unfold intervalBridgeLength at he
  rw [intervalLabel_inl, intervalLabel_inr] at he
  have hsize : 2*b-1+1=2*b := by omega
  simp only [hsize] at he hq
  have hmul : (((t+1)*(2*b) : ℕ):ℤ) = ((t:ℤ)+1)*(2*(b:ℤ)) := by push_cast; ring
  unfold firstRank adjusted state
  split_ifs at * <;> simp only [Nat.dist] at he <;> omega

/-- Literal state data of a gracefully labeled tree at a cut. -/
structure Core (b : ℕ) (V : Type u) where
  graph : SimpleGraph V
  edges : ℕ
  labeling : GracefulLabeling graph edges
  tree : graph.IsTree
  cut : ℕ
  cut_le : cut≤edges+1
  count : ℕ
  count_le : count*(2*b)≤edges
  noncross : ∀ e : graph.edgeSet,
    ¬edgeCrossesGap (fun x => (labeling.label x).val) cut e.val ↔
      IntervalPalette.InPrefix (2*b) count ((labeling.colors e).val+1)

namespace Core
variable {b : ℕ} {V : Type u}

def physical (C : Core b V) : ℤ := state b C.cut C.count

def rank (C : Core b V) (w : V) : ℤ := adjusted C.cut (C.labeling.label w).val

/-- Data for one actual insertion: an alpha-labeled path, its literal graceful
joined order, and the next noncrossing-prefix parameter. No numerical-history
or labeling-provider assumption is part of this structure. -/
structure Insertion (C : Core b V) (w : V) (hb : 0<b) where
  path : AlphaLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1)
  path_cut : path.cut=b
  graceful : IsGracefulOrder
    (bridgeGraph (SimpleGraph.pathGraph (2*b)) C.graph (pathFirst (by omega)) w)
    (intervalLabel path.toGracefulLabeling C.labeling C.cut C.cut_le)

namespace Insertion
variable {C : Core b V} {w : V} {hb : 0<b}

lemma bridge_length (I : C.Insertion w hb) :
    intervalBridgeLength I.path.toGracefulLabeling C.labeling C.cut C.cut_le
      (pathFirst (by omega)) w = (C.count+1)*(2*b) := by
  obtain ⟨s, hs, hcross, hlen⟩ := (intervalJoin_graceful_iff _ _ _ _ _ _).mp I.graceful
  have hsize : 2*b-1+1=2*b := by omega
  rw [hsize] at hs hcross hlen
  have heq : s=C.count := prefix_unique C.labeling (by omega) hs C.count_le
    (fun e => (hcross e).symm.trans (C.noncross e))
  simpa [heq] using hlen

lemma admissible (I : C.Insertion w hb) :
    0≤C.rank w-C.physical ∧ C.rank w-C.physical<2*(b:ℤ) :=
  admissible_of_bridge_eq C.labeling C.cut_le w hb I.path.toGracefulLabeling I.bridge_length

lemma first_rank (I : C.Insertion w hb) :
    (I.path.label (pathFirst (by omega))).val =
      firstRank b C.cut (C.labeling.label w).val (C.rank w-C.physical) :=
  firstRank_of_bridge_eq C.labeling C.cut_le w hb I.path.toGracefulLabeling I.bridge_length

noncomputable def nextPrefix (_I : C.Insertion w hb) : ℕ :=
  if C.rank w-C.physical<(b:ℤ) then C.count+1 else C.count

lemma prefix_bounds (I : C.Insertion w hb) :
    I.nextPrefix*(2*b)≤2*b-1+C.edges+1 ∧
    ∀ e : (bridgeGraph (SimpleGraph.pathGraph (2*b)) C.graph (pathFirst (by omega)) w).edgeSet,
      ¬edgeCrossesGap (fun x =>
        (intervalLabel I.path.toGracefulLabeling C.labeling C.cut C.cut_le x).val)
        (C.cut+b) e.val ↔ IntervalPalette.InPrefix (2*b) I.nextPrefix
        (edgeLength (fun x =>
          (intervalLabel I.path.toGracefulLabeling C.labeling C.cut C.cut_le x).val) e.val) := by
  apply interval_even_prefix_update I.path C.labeling hb I.path_cut
    C.cut C.cut_le (pathFirst (by omega)) w C.count I.nextPrefix
    C.count_le C.noncross I.bridge_length
  · unfold nextPrefix; split_ifs <;> omega
  · unfold nextPrefix; split_ifs <;> omega
  · rw [bridge_noncross_iff C.labeling C.cut_le w hb I.path.toGracefulLabeling
      I.admissible I.first_rank]
    unfold nextPrefix
    split_ifs <;> simp_all [rank, physical]

noncomputable def next (I : C.Insertion w hb) : Core b (Fin (2*b) ⊕ V) where
  graph := bridgeGraph (SimpleGraph.pathGraph (2*b)) C.graph (pathFirst (by omega)) w
  edges := 2*b-1+C.edges+1
  labeling := I.graceful.choose
  tree := insertion_isTree hb C.tree w
  cut := C.cut+b
  cut_le := by have := C.cut_le; omega
  count := I.nextPrefix
  count_le := I.prefix_bounds.1
  noncross := by
    intro e
    have hl : I.graceful.choose.label =
        intervalLabel I.path.toGracefulLabeling C.labeling C.cut C.cut_le := I.graceful.choose_spec
    have hc := I.graceful.choose.edge_length e
    rw [hl] at hc ⊢
    rw [← hc]
    exact I.prefix_bounds.2 e

@[simp] lemma next_label (I : C.Insertion w hb) :
    I.next.labeling.label =
      intervalLabel I.path.toGracefulLabeling C.labeling C.cut C.cut_le :=
  I.graceful.choose_spec

/-- Every position of the actual new path receives its literal inserted rank. -/
@[simp] lemma next_new_label (I : C.Insertion w hb) (j : Fin (2*b)) :
    (I.next.labeling.label (.inl j)).val = C.cut+(I.path.label j).val := by
  rw [I.next_label]
  rfl

/-- The attachment endpoint has the rank forced by the missing bridge length. -/
lemma next_first_label (I : C.Insertion w hb) :
    (I.next.labeling.label (.inl (pathFirst (by omega)))).val =
      C.cut + firstRank b C.cut (C.labeling.label w).val (C.rank w-C.physical) := by
  rw [I.next_new_label, I.first_rank]

@[simp] lemma next_old_label (I : C.Insertion w hb) (v : V) :
    (I.next.labeling.label (.inr v)).val = shifted b C.cut (C.labeling.label v).val := by
  rw [I.next_label]
  change (if (C.labeling.label v).val < C.cut then (C.labeling.label v).val
    else (C.labeling.label v).val+(2*b-1+1)) = _
  unfold shifted
  have hsize : 2*b-1+1=2*b := by omega
  simp only [hsize]

@[simp] lemma next_old_rank (I : C.Insertion w hb) (v : V) :
    I.next.rank (.inr v)=C.rank v := by
  unfold rank
  rw [I.next_old_label]
  exact adjusted_shifted _ _ _

lemma numerical_step (I : C.Insertion w hb) :
    EulerState.Step (b:ℤ) (C.rank w) C.physical I.next.physical := by
  have hz := I.admissible
  by_cases h : C.rank w-C.physical<(b:ℤ)
  · left
    refine ⟨hz.1, h, ?_⟩
    change state b (C.cut+b) I.nextPrefix = C.physical-(b:ℤ)
    rw [show I.nextPrefix = C.count+1 from if_pos h]
    simp only [physical, state]
    push_cast
    ring
  · right
    refine ⟨by omega, hz.2, ?_⟩
    change state b (C.cut+b) I.nextPrefix = C.physical+(b:ℤ)
    rw [show I.nextPrefix = C.count from if_neg h]
    simp only [physical, state]
    push_cast
    ring

end Insertion

/-- Every allowed numerical step is realized by an actual path insertion. -/
theorem insertion_of_step (C : Core b V) (w : V) (hb : 0<b) {l' : ℤ}
    (hs : EulerState.Step (b:ℤ) (C.rank w) C.physical l') :
    ∃ I : C.Insertion w hb, I.next.physical=l' := by
  have hz : 0≤C.rank w-C.physical ∧ C.rank w-C.physical<2*(b:ℤ) := by
    rcases hs with h|h <;> omega
  obtain ⟨f, hf, hgr⟩ := (exists_graceful_insertion_iff C.labeling C.cut_le w hb
    C.count_le C.noncross).mpr hz
  let I : C.Insertion w hb := ⟨f,hf,hgr⟩
  refine ⟨I, ?_⟩
  have hi := I.numerical_step
  rcases hs with hs|hs <;> rcases hi with hi|hi <;> omega

/-- The constructive step may additionally prescribe both endpoint ranks of
the inserted alpha path. This is the actual Cattell path used in the lift. -/
theorem insertion_of_step_with_endpoints (C : Core b V) (w : V) (hb : 0<b) {l' : ℤ}
    (hs : EulerState.Step (b:ℤ) (C.rank w) C.physical l') :
    ∃ I : C.Insertion w hb, I.next.physical=l' ∧
      let q := firstRank b C.cut (C.labeling.label w).val (C.rank w-C.physical)
      (I.path.label (pathFirst (by omega))).val=q ∧
      (I.path.label (pathLast (by omega))).val = if q<b then b+q else q-b := by
  have hz : 0≤C.rank w-C.physical ∧ C.rank w-C.physical<2*(b:ℤ) := by
    rcases hs with h|h <;> omega
  let q := firstRank b C.cut (C.labeling.label w).val (C.rank w-C.physical)
  obtain ⟨f,hcut,hfirst,hlast⟩ := exists_path b q hb (firstRank_lt hb hz)
  have hg : IsGracefulOrder
      (bridgeGraph (SimpleGraph.pathGraph (2*b)) C.graph (pathFirst (by omega)) w)
      (intervalLabel f.toGracefulLabeling C.labeling C.cut C.cut_le) := by
    apply (intervalJoin_graceful_iff _ _ _ _ _ _).mpr
    have hsize : 2*b-1+1=2*b := by omega
    rw [hsize]
    exact ⟨C.count,C.count_le,C.noncross,
      bridge_eq C.labeling C.cut_le w hb f.toGracefulLabeling hz hfirst⟩
  let I : C.Insertion w hb := ⟨f,hcut,hg⟩
  refine ⟨I,?_,hfirst,hlast⟩
  have hi := I.numerical_step
  rcases hs with hs|hs <;> rcases hi with hi|hi <;> omega

end Core
end ExactPath.EvenInsertion
