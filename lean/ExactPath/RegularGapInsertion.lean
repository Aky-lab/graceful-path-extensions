import ExactPath.RegularGap
import ExactPath.RegularGapConnected

namespace ExactPath.RegularGap

universe u v
variable {U : Type u} {V : Type v} {K : SimpleGraph U} {G : SimpleGraph V} {n : ℕ}

/-- Insert an actual singleton graph and keep the old graph as the right summand. -/
abbrev LeafGraph (K : SimpleGraph U) (G : SimpleGraph V) (tip : U) (parent : V) :=
  bridgeGraph K G tip parent

noncomputable abbrev leafRanks (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) : U ⊕ V → ℕ :=
  fun x => (intervalLabel s f h hh x).val

@[simp] theorem leafRanks_old (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (x : V) :
    leafRanks s f h hh (.inr x) = openRank h (f.label x).val := rfl

@[simp] theorem leafRanks_new (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (x : U) : leafRanks s f h hh (.inl x) = h := by
  have := (s.label x).isLt
  simp only [leafRanks, intervalLabel_inl]
  omega

/-- This is exactly the parent-to-new-tip distance, on the supplied vertex identities. -/
def leafDistance (h r : ℕ) : ℕ := Nat.dist h (openRank h r)

@[simp] theorem leafBridge_length (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V) :
    intervalBridgeLength s f h hh tip parent = leafDistance h (f.label parent).val := by
  change Nat.dist (leafRanks s f h hh (.inl tip)) (leafRanks s f h hh (.inr parent)) = _
  rw [leafRanks_new, leafRanks_old]
  rfl

/-- A one-leaf insertion succeeds exactly when its actual new edge fills the
missing length of the actual predecessor cut. -/
theorem leaf_graceful_iff (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V) :
    IsGracefulOrder (LeafGraph K G tip parent) (intervalLabel s f h hh) ↔
      ∃ D, 1 ≤ D ∧ D ≤ n+1 ∧
        HasThreshold G (fun x => (f.label x).val) h D ∧
        leafDistance h (f.label parent).val = D := by
  rw [intervalJoin_graceful_iff_lengths]
  constructor
  · rintro ⟨t, ht, hc, hb⟩
    refine ⟨t+1, by omega, by omega, ?_, ?_⟩
    · intro e
      have he := hc e
      have hl := order_edgeLength_bounds f.label e
      have hp : IntervalPalette.InPrefix (0+1) t (edgeLength (fun x => (f.label x).val) e.val) ↔
          edgeLength (fun x => (f.label x).val) e.val ≤ t := by
        constructor
        · intro h; simpa using IntervalPalette.prefix_le h
        · intro h; exact ⟨_, hl.1, h, by omega⟩
      rw [hp] at he
      exact ⟨fun hx => by have := he.not.mp (not_not.mpr hx); omega,
        fun hx => by by_contra hn; have := he.mp hn; omega⟩
    · simpa only [leafBridge_length, Nat.zero_add, Nat.mul_one] using hb
  · rintro ⟨D, hD, hDn, hc, hb⟩
    refine ⟨D-1, by omega, ?_, ?_⟩
    · intro e
      have he := hc e
      have hl := order_edgeLength_bounds f.label e
      constructor
      · intro hx
        have hn := he.not.mp hx
        exact ⟨_, hl.1, by omega, by omega⟩
      · rintro ⟨j, hj, hjD, hdj⟩
        simp only [Nat.zero_add, Nat.mul_one] at hdj
        intro hx
        have hn := he.mp hx
        omega
    · rw [leafBridge_length, hb]
      omega

/-- On each literal old edge, regular insertion skips precisely its missing length. -/
theorem leaf_old_length (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) {D : ℕ}
    (hc : HasThreshold G (fun x => (f.label x).val) h D) (e : G.edgeSet) :
    edgeLength (leafRanks s f h hh) (e.val.map Sum.inr) =
      skipLength D (edgeLength (fun x => (f.label x).val) e.val) := by
  classical
  rw [edgeLength_map]
  change edgeLength (fun x => openRank h (f.label x).val) e.val = _
  rw [opened_length]
  simp only [skipLength, hc e]
  split <;> omega

/-- Old cutsets project without losing or renaming any original edge. -/
theorem leaf_old_crossing (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (q : ℕ) (e : G.edgeSet) :
    edgeCrossesGap (leafRanks s f h hh) q (e.val.map Sum.inr) ↔
      edgeCrossesGap (fun x => (f.label x).val) (projectGap h q) e.val := by
  have he : edgeCrossesGap (leafRanks s f h hh) q (e.val.map Sum.inr) ↔
      edgeCrossesGap (fun x => openRank h (f.label x).val) q e.val := by
    induction e.val using Sym2.inductionOn with
    | _ x y => rfl
  exact he.trans (crossing_project _ h q e.val)

/-- A suffix cut after a successful insertion restricts to a suffix predecessor cut. -/
theorem threshold_projects (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V) {D q A : ℕ}
    (hc : HasThreshold G (fun x => (f.label x).val) h D)
    (ha : HasThreshold (LeafGraph K G tip parent) (leafRanks s f h hh) q A) :
    HasThreshold G (fun x => (f.label x).val) (projectGap h q) (projectThreshold D A) := by
  intro e
  have he := ha (bridgeEdge K G tip parent (.inr (some e)))
  change edgeCrossesGap (leafRanks s f h hh) q (e.val.map Sum.inr) ↔
    A ≤ edgeLength (leafRanks s f h hh) (e.val.map Sum.inr) at he
  rw [leaf_old_crossing, leaf_old_length s f h hh hc, skipLength_ge_iff] at he
  exact he

/-- Hence no irregular predecessor gap can be opened by a sequence of individually
successful leaf insertions without changing the predecessor order. -/
theorem regular_projects (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V)
    (f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1))
    (hf' : f'.label = intervalLabel s f h hh) (q : ℕ)
    (hq : Regular (LeafGraph K G tip parent) (leafRanks s f h hh) q) :
    Regular G (fun x => (f.label x).val) (projectGap h q) := by
  have hok : IsGracefulOrder (LeafGraph K G tip parent) (intervalLabel s f h hh) := ⟨f', hf'⟩
  obtain ⟨D, hD, hDn, hc, _⟩ := (leaf_graceful_iff s f h hh tip parent).mp hok
  have hq' : Regular (LeafGraph K G tip parent) (fun x => (f'.label x).val) q := by
    simpa only [hf'] using hq
  obtain ⟨A, hA, hAn, ha⟩ := (regular_iff_threshold f' q).mp hq'
  have ha' : HasThreshold (LeafGraph K G tip parent) (leafRanks s f h hh) q A := by
    simpa only [hf'] using ha
  apply (regular_iff_threshold f (projectGap h q)).mpr
  refine ⟨projectThreshold D A, ?_, ?_, threshold_projects s f h hh tip parent hc ha'⟩ <;>
    dsimp [projectThreshold] <;> split_ifs <;> omega

/-- A connected graph cannot have two positive cuts with the same suffix threshold. -/
theorem gap_eq_of_threshold {p q D : ℕ} (f : GracefulLabeling G n) (hG : G.Connected)
    (hp : 0 < p) (hpn : p ≤ n+1) (hq : 0 < q) (hqn : q ≤ n+1)
    (hpD : HasThreshold G (fun x => (f.label x).val) p D)
    (hqD : HasThreshold G (fun x => (f.label x).val) q D) : p = q :=
  gap_eq_of_crossing_iff hG f.label hp hpn hq hqn (fun e => (hpD e).trans (hqD e).symm)

/-- A cut in the enlarged graph is a suffix exactly when both its literal old
edges and its one literal new edge obey the threshold comparison. -/
theorem leaf_threshold_iff (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V) {D q A : ℕ}
    (hc : HasThreshold G (fun x => (f.label x).val) h D) :
    HasThreshold (LeafGraph K G tip parent) (leafRanks s f h hh) q A ↔
      (∀ e : G.edgeSet,
        edgeCrossesGap (fun x => (f.label x).val) (projectGap h q) e.val ↔
          A ≤ skipLength D (edgeLength (fun x => (f.label x).val) e.val)) ∧
      (edgeCrossesGap (leafRanks s f h hh) q s(Sum.inl tip, Sum.inr parent) ↔
        A ≤ leafDistance h (f.label parent).val) := by
  constructor
  · intro ha
    constructor
    · intro e
      have he := ha (bridgeEdge K G tip parent (.inr (some e)))
      change edgeCrossesGap (leafRanks s f h hh) q (e.val.map Sum.inr) ↔
        A ≤ edgeLength (leafRanks s f h hh) (e.val.map Sum.inr) at he
      simpa only [leaf_old_crossing, leaf_old_length s f h hh hc] using he
    · simpa only [bridgeEdge, edgeLength_mk, leafRanks_new, leafRanks_old, leafDistance] using
        ha (bridgeEdge K G tip parent (.inr none))
  · rintro ⟨ho, hn⟩ e
    obtain ⟨tag, rfl⟩ := (bridgeEdge_bijective K G tip parent).2 e
    cases tag with
    | inl e => exact Fin.elim0 (s.colors e)
    | inr e =>
      cases e with
      | none =>
        simpa only [bridgeEdge, edgeLength_mk, leafRanks_new, leafRanks_old, leafDistance] using hn
      | some e =>
        change edgeCrossesGap (leafRanks s f h hh) q (e.val.map Sum.inr) ↔
          A ≤ edgeLength (leafRanks s f h hh) (e.val.map Sum.inr)
        simpa only [leaf_old_crossing, leaf_old_length s f h hh hc] using ho e

/-- Both gaps adjacent to the inserted slot are regular. Their thresholds are
exactly `D` and `D+1`; the parent's side decides their order. -/
theorem adjacent_thresholds (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V) {D : ℕ}
    (_hD : 1 ≤ D) (hc : HasThreshold G (fun x => (f.label x).val) h D)
    (hd : leafDistance h (f.label parent).val = D) :
    HasThreshold (LeafGraph K G tip parent) (leafRanks s f h hh) h
      (if (f.label parent).val < h then D else D+1) ∧
    HasThreshold (LeafGraph K G tip parent) (leafRanks s f h hh) (h+1)
      (if (f.label parent).val < h then D+1 else D) := by
  constructor <;> apply (leaf_threshold_iff s f h hh tip parent hc).mpr
  all_goals
    constructor
    · intro e
      have hp0 : projectGap h h = h := by simp [projectGap]
      have hp1 : projectGap h (h+1) = h := by simp [projectGap]
      simp only [hp0, hp1]
      exact (hc e).trans (by dsimp [skipLength]; split_ifs <;> omega)
    · simp only [edgeCrossesGap_mk, leafRanks_new, leafRanks_old, openRank, hd]
      split_ifs <;> omega

/-- The unique candidate new threshold of an old regular gap distinct from the
insertion gap's threshold. -/
def liftThreshold (D A : ℕ) : ℕ := if A < D then A else A+1

theorem lifted_threshold_comparison {D A d : ℕ} :
    liftThreshold D A ≤ skipLength D d ↔ A ≤ d := by
  dsimp [liftThreshold, skipLength]
  split_ifs <;> omega

/-- Exact survival condition on every other old regular cut: the new edge crosses
its lifted cut if and only if the first inserted length is larger than its threshold. -/
theorem lifted_threshold_iff (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V) {D q A : ℕ}
    (hc : HasThreshold G (fun x => (f.label x).val) h D)
    (hd : leafDistance h (f.label parent).val = D)
    (ha : HasThreshold G (fun x => (f.label x).val) (projectGap h q) A)
    (_hne : A ≠ D) :
    HasThreshold (LeafGraph K G tip parent) (leafRanks s f h hh) q (liftThreshold D A) ↔
      (edgeCrossesGap (leafRanks s f h hh) q s(Sum.inl tip, Sum.inr parent) ↔ A < D) := by
  rw [leaf_threshold_iff s f h hh tip parent hc]
  have ho : ∀ e : G.edgeSet,
      edgeCrossesGap (fun x => (f.label x).val) (projectGap h q) e.val ↔
        liftThreshold D A ≤ skipLength D (edgeLength (fun x => (f.label x).val) e.val) := by
    intro e
    rw [lifted_threshold_comparison]
    exact ha e
  rw [and_iff_right ho, hd]
  have hb : liftThreshold D A ≤ D ↔ A < D := by dsimp [liftThreshold]; split_ifs <;> omega
  rw [hb]

/-- Survival as collision-freeness, with no unspecified threshold hidden in the conclusion. -/
theorem regular_survives_iff (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V) {D q A : ℕ}
    (f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1))
    (hf' : f'.label = intervalLabel s f h hh)
    (hD : 1 ≤ D) (hDn : D ≤ n+1) (hA : 1 ≤ A) (hAn : A ≤ n+1)
    (hc : HasThreshold G (fun x => (f.label x).val) h D)
    (hd : leafDistance h (f.label parent).val = D)
    (ha : HasThreshold G (fun x => (f.label x).val) (projectGap h q) A)
    (hne : A ≠ D) :
    Regular (LeafGraph K G tip parent) (leafRanks s f h hh) q ↔
      (edgeCrossesGap (leafRanks s f h hh) q s(Sum.inl tip, Sum.inr parent) ↔ A < D) := by
  have heq : (fun x => (f'.label x).val) = leafRanks s f h hh := by simp only [hf']
  constructor
  · intro hr
    rw [← heq, regular_iff_threshold f' q] at hr
    obtain ⟨B, hB, hBn, hb⟩ := hr
    rw [heq] at hb
    have hp := threshold_projects s f h hh tip parent hc hb
    have hAB : A = projectThreshold D B :=
      threshold_unique f hA hAn
        (by dsimp [projectThreshold]; split_ifs <;> omega)
        (by dsimp [projectThreshold]; split_ifs <;> omega) ha hp
    have hBval : B = liftThreshold D A := by
      dsimp [projectThreshold] at hAB
      dsimp [liftThreshold]
      split_ifs at * <;> omega
    rw [hBval] at hb
    exact (lifted_threshold_iff s f h hh tip parent hc hd ha hne).mp hb
  · intro hx
    rw [← heq, regular_iff_threshold f' q]
    refine ⟨liftThreshold D A, ?_, ?_, ?_⟩
    · dsimp [liftThreshold]; split_ifs <;> omega
    · dsimp [liftThreshold]; split_ifs <;> omega
    · rw [heq]
      exact (lifted_threshold_iff s f h hh tip parent hc hd ha hne).mpr hx

/-- Both literal adjacent cuts are collision-free after any successful insertion. -/
theorem adjacent_regular (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V)
    (f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1))
    (hf' : f'.label = intervalLabel s f h hh) :
    Regular (LeafGraph K G tip parent) (leafRanks s f h hh) h ∧
      Regular (LeafGraph K G tip parent) (leafRanks s f h hh) (h+1) := by
  obtain ⟨D, hD, hDn, hc, hd⟩ := (leaf_graceful_iff s f h hh tip parent).mp ⟨f', hf'⟩
  have ha := adjacent_thresholds s f h hh tip parent hD hc hd
  have heq : (fun x => (f'.label x).val) = leafRanks s f h hh := by simp only [hf']
  constructor
  · rw [← heq, regular_iff_threshold f' h]
    refine ⟨if (f.label parent).val < h then D else D+1, ?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [heq]; exact ha.1
  · rw [← heq, regular_iff_threshold f' (h+1)]
    refine ⟨if (f.label parent).val < h then D+1 else D, ?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [heq]; exact ha.2

end ExactPath.RegularGap
