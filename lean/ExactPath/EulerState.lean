import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer insertion states and edge-indexed Euler trails

This file formalizes the numerical state system in Section 3, independently of
any graph labeling or path-endpoint existence theorem.  In particular, `Step`
means the stated interval test and state update, not an actual graph insertion.

All division is Lean's Euclidean integer division.  The positive divisor is the
half-width `b`; negative folded ranks and negative states are allowed.
-/

namespace ExactPath.EulerState

/-- The integer-line edge for a request has endpoints `bin - 1` and `bin`. -/
def bin (b l₀ x : ℤ) : ℤ := (x - l₀) / b

/-- The physical state corresponding to integer-line vertex `k`. -/
def position (b l₀ k : ℤ) : ℤ := l₀ + b * k

/-- The raw numerical update for one individually identified request. -/
def Step (b x l l' : ℤ) : Prop :=
  (0 ≤ x - l ∧ x - l < b ∧ l' = l - b) ∨
  (b ≤ x - l ∧ x - l < 2 * b ∧ l' = l + b)

/-- An edge with upper endpoint `j` can be traversed in either direction. -/
def Traverses (j k k' : ℤ) : Prop :=
  (k = j ∧ k' = j - 1) ∨ (k = j - 1 ∧ k' = j)

/-- The lower half of the admissible interval is exactly the upper endpoint. -/
theorem low_half_iff {b l₀ x k : ℤ} (hb : 0 < b) :
    (0 ≤ x - position b l₀ k ∧ x - position b l₀ k < b) ↔
      bin b l₀ x = k := by
  rw [bin, Int.ediv_eq_iff_of_pos hb]
  dsimp [position]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

/-- The upper half of the admissible interval is exactly the lower endpoint. -/
theorem high_half_iff {b l₀ x k : ℤ} (hb : 0 < b) :
    (b ≤ x - position b l₀ k ∧ x - position b l₀ k < 2 * b) ↔
      bin b l₀ x = k + 1 := by
  rw [bin, Int.ediv_eq_iff_of_pos hb]
  dsimp [position]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

/-- A request is usable precisely at one of its two assigned edge endpoints. -/
theorem usable_iff_endpoint {b l₀ x k : ℤ} (hb : 0 < b) :
    (0 ≤ x - position b l₀ k ∧ x - position b l₀ k < 2 * b) ↔
      k = bin b l₀ x ∨ k = bin b l₀ x - 1 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    by_cases h : x - position b l₀ k < b
    · exact Or.inl ((low_half_iff hb).1 ⟨h₁, h⟩).symm
    · have := (high_half_iff hb).1 ⟨by omega, h₂⟩
      exact Or.inr (by omega)
  · rintro (h | h)
    · have hl := (low_half_iff hb).2 h.symm
      exact ⟨hl.1, by omega⟩
    · have hh := (high_half_iff (l₀ := l₀) (x := x) (k := k) hb).2 (by omega)
      exact ⟨by omega, hh.2⟩

/-- The affine state coordinate is injective when the half-width is positive. -/
theorem position_injective {b l₀ : ℤ} (hb : 0 < b) :
    Function.Injective (position b l₀) := by
  intro k k' h
  dsimp [position] at h
  nlinarith

@[simp] theorem position_zero (b l₀ : ℤ) : position b l₀ 0 = l₀ := by
  simp [position]

/-- At reachable positions, Euclidean division recovers the exact state. -/
theorem coordinate_position {b : ℤ} (hb : 0 < b) (l₀ k : ℤ) :
    (position b l₀ k - l₀) / b = k := by
  apply (Int.ediv_eq_iff_of_pos hb).2
  dsimp [position]
  constructor <;> nlinarith

/-- Each allowed physical update traverses the corresponding edge, and vice versa. -/
theorem step_iff_traverses {b l₀ x k k' : ℤ} (hb : 0 < b) :
    Step b x (position b l₀ k) (position b l₀ k') ↔
      Traverses (bin b l₀ x) k k' := by
  constructor
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · have hj := (low_half_iff hb).1 ⟨h₁, h₂⟩
      refine Or.inl ⟨hj.symm, ?_⟩
      dsimp [position] at h₃
      nlinarith
    · have hj := (high_half_iff hb).1 ⟨h₁, h₂⟩
      refine Or.inr ⟨by omega, ?_⟩
      dsimp [position] at h₃
      nlinarith
  · rintro (⟨hk, hk'⟩ | ⟨hk, hk'⟩)
    · have hl := (low_half_iff hb).2 hk.symm
      refine Or.inl ⟨hl.1, hl.2, ?_⟩
      dsimp [position]
      rw [hk, hk']
      ring
    · have hh := (high_half_iff (l₀ := l₀) (x := x) (k := k) hb).2 (by omega)
      refine Or.inr ⟨hh.1, hh.2, ?_⟩
      dsimp [position]
      rw [hk, hk']
      ring

/-- A single raw update preserves the affine integer lattice. -/
theorem step_iff_exists_traversal {b l₀ x k l' : ℤ} (hb : 0 < b) :
    Step b x (position b l₀ k) l' ↔
      ∃ k', l' = position b l₀ k' ∧ Traverses (bin b l₀ x) k k' := by
  constructor
  · intro hs
    have hl : ∃ k', l' = position b l₀ k' := by
      rcases hs with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩
      · exact ⟨k - 1, by dsimp [position]; ring⟩
      · exact ⟨k + 1, by dsimp [position]; ring⟩
    obtain ⟨k', hk'⟩ := hl
    refine ⟨k', hk', ?_⟩
    rw [hk'] at hs
    exact (step_iff_traverses hb).1 hs
  · rintro ⟨k', rfl, ht⟩
    exact (step_iff_traverses hb).2 ht

end ExactPath.EulerState

namespace ExactPath.EulerState

universe u v

/-- An undirected multigraph with named edge instances.  Distinct edge IDs may
have identical endpoints; no quotient by endpoints is taken. -/
structure EdgeIndexedGraph (V : Type v) (E : Type u) where
  first : E → V
  second : E → V

namespace EdgeIndexedGraph

variable {V : Type v} {E : Type u}

/-- A named edge may be used in either orientation. -/
def Adj (G : EdgeIndexedGraph V E) (e : E) (a z : V) : Prop :=
  (a = G.first e ∧ z = G.second e) ∨
  (a = G.second e ∧ z = G.first e)

/-- A genuine vertex-contiguous walk, recording every edge ID in order. -/
inductive Walk (G : EdgeIndexedGraph V E) : V → List E → V → Prop
  | nil (a : V) : Walk G a [] a
  | cons {a m z : V} {e : E} {es : List E} :
      G.Adj e a m → Walk G m es z → Walk G a (e :: es) z

/-- An Euler trail traverses every edge instance, and repeats no edge instance. -/
def IsEulerTrail (G : EdgeIndexedGraph V E) (a : V) (es : List E) (z : V) : Prop :=
  G.Walk a es z ∧ es.Nodup ∧ ∀ e, e ∈ es

/-- Reachability in the underlying multigraph, allowing repeated edges. -/
def Reachable (G : EdgeIndexedGraph V E) (a z : V) : Prop :=
  ∃ es, G.Walk a es z

@[simp] theorem walk_nil_iff (G : EdgeIndexedGraph V E) (a z : V) :
    G.Walk a [] z ↔ z = a := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil _

@[simp] theorem walk_cons_iff (G : EdgeIndexedGraph V E) (a z : V)
    (e : E) (es : List E) :
    G.Walk a (e :: es) z ↔ ∃ m, G.Adj e a m ∧ G.Walk m es z := by
  constructor
  · intro h
    cases h with
    | cons ha hw => exact ⟨_, ha, hw⟩
  · rintro ⟨m, ha, hw⟩
    exact .cons ha hw

/-- The edge list of an Euler trail is a duplicate-free enumeration of the
edge type.  Thus parallel edges cannot be merged or silently discarded. -/
theorem isEulerTrail_nodup (G : EdgeIndexedGraph V E) {a z : V} {es : List E}
    (h : G.IsEulerTrail a es z) : es.Nodup := h.2.1

theorem isEulerTrail_uses (G : EdgeIndexedGraph V E) {a z : V} {es : List E}
    (h : G.IsEulerTrail a es z) (e : E) : e ∈ es := h.2.2 e

end EdgeIndexedGraph

/-- Each request ID supplies one distinct edge, even if folded ranks or bins
coincide.  The vertex set is all integers. -/
def requestGraph {ι : Type u} (b l₀ : ℤ) (x : ι → ℤ) :
    EdgeIndexedGraph ℤ ι where
  first i := bin b l₀ (x i)
  second i := bin b l₀ (x i) - 1

@[simp] theorem requestGraph_adj {ι : Type u} (b l₀ : ℤ) (x : ι → ℤ)
    (i : ι) (k k' : ℤ) :
    (requestGraph b l₀ x).Adj i k k' ↔ Traverses (bin b l₀ (x i)) k k' :=
  Iff.rfl

/-- A raw physical-state insertion history.  Its elements are request IDs,
not folded ranks; the same rank can occur on several different requests. -/
inductive History {ι : Type u} (b : ℤ) (x : ι → ℤ) : ℤ → List ι → ℤ → Prop
  | nil (l : ℤ) : History b x l [] l
  | cons {l m z : ℤ} {i : ι} {is : List ι} :
      Step b (x i) l m → History b x m is z → History b x l (i :: is) z

/-- Every request is used exactly once in a complete numerical history. -/
def IsCompleteHistory {ι : Type u} (b : ℤ) (x : ι → ℤ)
    (l : ℤ) (is : List ι) (z : ℤ) : Prop :=
  History b x l is z ∧ is.Nodup ∧ ∀ i, i ∈ is

/-- Exact equivalence for a fixed request order, including final physical
state.  This also proves that every reachable state lies on the affine lattice. -/
theorem history_iff_walk {ι : Type u} {b : ℤ} (hb : 0 < b)
    (l₀ : ℤ) (x : ι → ℤ) (is : List ι) (k z : ℤ) :
    History b x (position b l₀ k) is z ↔
      ∃ k', z = position b l₀ k' ∧ (requestGraph b l₀ x).Walk k is k' := by
  induction is generalizing k z with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨k, rfl, .nil k⟩
    · rintro ⟨k', hz, hw⟩
      have hk' := (EdgeIndexedGraph.walk_nil_iff _ _ _).1 hw
      subst k'
      subst z
      exact .nil _
  | cons i is ih =>
    constructor
    · intro h
      cases h with
      | cons hs hh =>
        obtain ⟨m, hm, ht⟩ := (step_iff_exists_traversal hb).1 hs
        rw [hm] at hh
        obtain ⟨k', hz, hw⟩ := (ih m z).1 hh
        exact ⟨k', hz, .cons ht hw⟩
    · rintro ⟨k', hz, hw⟩
      obtain ⟨m, ht, hw'⟩ := (EdgeIndexedGraph.walk_cons_iff _ _ _ _ _).1 hw
      refine .cons ((step_iff_traverses hb).2 ht) ?_
      exact (ih m z).2 ⟨k', hz, hw'⟩

/-- Version where both endpoint states have already been normalized. -/
theorem history_positions_iff_walk {ι : Type u} {b : ℤ} (hb : 0 < b)
    (l₀ : ℤ) (x : ι → ℤ) (is : List ι) (k k' : ℤ) :
    History b x (position b l₀ k) is (position b l₀ k') ↔
      (requestGraph b l₀ x).Walk k is k' := by
  rw [history_iff_walk hb]
  constructor
  · rintro ⟨z, hz, hw⟩
    have h := (position_injective hb) hz
    subst z
    exact hw
  · intro hw
    exact ⟨k', rfl, hw⟩

/-- For the same edge-ID list, a complete numerical insertion history is
exactly an edge-indexed Euler trail. -/
theorem complete_history_iff_euler_trail {ι : Type u} {b : ℤ} (hb : 0 < b)
    (l₀ : ℤ) (x : ι → ℤ) (is : List ι) (k k' : ℤ) :
    IsCompleteHistory b x (position b l₀ k) is (position b l₀ k') ↔
      (requestGraph b l₀ x).IsEulerTrail k is k' := by
  unfold IsCompleteHistory EdgeIndexedGraph.IsEulerTrail
  rw [history_positions_iff_walk hb]

/-- The numerical state/Euler-trail equivalence underlying Section 3.

This theorem does not assume a labeling provider or an actual graph-insertion
bridge.  Those are separate prerequisites for using this state model to prove
Theorem 3 of the paper.  Empty request types and parallel requests are included. -/
theorem exists_complete_history_iff_euler_trail {ι : Type u} {b : ℤ} (hb : 0 < b)
    (l₀ : ℤ) (x : ι → ℤ) :
    (∃ is z, IsCompleteHistory b x l₀ is z) ↔
      ∃ is k', (requestGraph b l₀ x).IsEulerTrail 0 is k' := by
  constructor
  · rintro ⟨is, z, hh, hnd, hall⟩
    have hh' : History b x (position b l₀ 0) is z := by simpa using hh
    obtain ⟨k', hz, hw⟩ := (history_iff_walk hb l₀ x is 0 z).1 hh'
    exact ⟨is, k', hw, hnd, hall⟩
  · rintro ⟨is, k', hw, hnd, hall⟩
    refine ⟨is, position b l₀ k', ?_, hnd, hall⟩
    have hh := (history_positions_iff_walk hb l₀ x is 0 k').2 hw
    simpa using hh

/-- The empty request type has the empty complete history and empty Euler trail. -/
theorem empty_instance {ι : Type u} [IsEmpty ι] (b l₀ : ℤ) (x : ι → ℤ) :
    IsCompleteHistory b x l₀ [] l₀ ∧
      (requestGraph b l₀ x).IsEulerTrail 0 [] 0 := by
  constructor
  · exact ⟨.nil _, List.nodup_nil, fun i => isEmptyElim i⟩
  · exact ⟨.nil _, List.nodup_nil, fun i => isEmptyElim i⟩

end ExactPath.EulerState

namespace ExactPath.EulerState.EdgeIndexedGraph

universe u v
variable {V : Type v} {E : Type u}

/-- Prefixing an edge gives reachability from the previous vertex. -/
theorem Reachable.prepend {G : EdgeIndexedGraph V E} {a m z : V} {e : E}
    (h : G.Reachable m z) (ha : G.Adj e a m) : G.Reachable a z := by
  obtain ⟨es, hw⟩ := h
  exact ⟨e :: es, .cons ha hw⟩

/-- Every used edge's endpoints are reachable from the walk's starting vertex. -/
theorem Walk.reaches_edge_ends {G : EdgeIndexedGraph V E} {a z : V}
    {es : List E} (hw : G.Walk a es z) (e : E) (he : e ∈ es) :
    G.Reachable a (G.first e) ∧ G.Reachable a (G.second e) := by
  induction hw with
  | nil => simp at he
  | @cons a m z e' es ha hw ih =>
    rcases List.mem_cons.1 he with h | he
    · subst e'
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨[], .nil _⟩, ⟨[e], .cons (Or.inl ⟨rfl, rfl⟩) (.nil _)⟩⟩
      · exact ⟨⟨[e], .cons (Or.inr ⟨rfl, rfl⟩) (.nil _)⟩, ⟨[], .nil _⟩⟩
    · have hh := ih he
      exact ⟨hh.1.prepend ha, hh.2.prepend ha⟩

/-- An Euler trail connects its starting vertex to every nonisolated vertex.
This formulation remains correct for empty graphs and arbitrary parallel edges. -/
theorem IsEulerTrail.reaches_edge_ends {G : EdgeIndexedGraph V E} {a z : V}
    {es : List E} (h : G.IsEulerTrail a es z) (e : E) :
    G.Reachable a (G.first e) ∧ G.Reachable a (G.second e) :=
  h.1.reaches_edge_ends e (h.2.2 e)

section Degree
variable [DecidableEq V]

/-- Incidence multiplicity: a loop contributes two, all other edges zero or one. -/
def incidenceCount (G : EdgeIndexedGraph V E) (e : E) (v : V) : ℕ :=
  (if v = G.first e then 1 else 0) + (if v = G.second e then 1 else 0)

/-- Degree counted over an explicit edge-ID list. -/
def degreeAlong (G : EdgeIndexedGraph V E) (es : List E) (v : V) : ℕ :=
  (es.map (fun e => G.incidenceCount e v)).sum

/-- The usual degree in a finite edge-indexed multigraph. -/
def degree [Fintype E] (G : EdgeIndexedGraph V E) (v : V) : ℕ :=
  ∑ e, G.incidenceCount e v

lemma incidenceCount_of_adj {G : EdgeIndexedGraph V E} {e : E} {a z : V}
    (ha : G.Adj e a z) (v : V) :
    G.incidenceCount e v = (if v = a then 1 else 0) + (if v = z then 1 else 0) := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · dsimp [incidenceCount]
    omega

/-- Along any walk, internal incidences cancel modulo two. -/
theorem Walk.degreeAlong_mod_two {G : EdgeIndexedGraph V E} {a z : V}
    {es : List E} (hw : G.Walk a es z) (v : V) :
    G.degreeAlong es v % 2 =
      ((if v = a then 1 else 0) + (if v = z then 1 else 0)) % 2 := by
  induction hw with
  | nil a =>
    by_cases h : v = a <;> simp [degreeAlong, h]
  | @cons a m z e es ha hw ih =>
    have hc := incidenceCount_of_adj ha v
    simp only [degreeAlong, List.map_cons, List.sum_cons] at *
    rw [hc, Nat.add_mod, ih]
    by_cases h₁ : v = a <;> by_cases h₂ : v = m <;> by_cases h₃ : v = z <;>
      simp_all

/-- A duplicate-free exhaustive edge list computes the actual graph degree. -/
theorem degree_eq_degreeAlong [Fintype E] {G : EdgeIndexedGraph V E}
    {es : List E} (hnd : es.Nodup) (hall : ∀ e, e ∈ es) (v : V) :
    G.degree v = G.degreeAlong es v := by
  classical
  have hset : es.toFinset = Finset.univ := by
    ext e
    simp [hall e]
  unfold degree degreeAlong
  rw [← hset, List.sum_toFinset _ hnd]

/-- The endpoint parity condition is necessary for an Euler trail. -/
theorem IsEulerTrail.degree_mod_two [Fintype E] {G : EdgeIndexedGraph V E}
    {a z : V} {es : List E} (h : G.IsEulerTrail a es z) (v : V) :
    G.degree v % 2 =
      ((if v = a then 1 else 0) + (if v = z then 1 else 0)) % 2 := by
  rw [degree_eq_degreeAlong h.2.1 h.2.2]
  exact h.1.degreeAlong_mod_two v

/-- All degrees are even when an Euler trail closes to a circuit. -/
theorem IsEulerTrail.even_degree_of_closed [Fintype E] {G : EdgeIndexedGraph V E}
    {a : V} {es : List E} (h : G.IsEulerTrail a es a) (v : V) :
    Even (G.degree v) := by
  have hp := h.degree_mod_two v
  rw [Nat.even_iff]
  by_cases hv : v = a <;> simpa [hv] using hp

/-- An open Euler trail has odd degree precisely at its two distinct endpoints. -/
theorem IsEulerTrail.odd_degree_iff [Fintype E] {G : EdgeIndexedGraph V E}
    {a z : V} {es : List E} (h : G.IsEulerTrail a es z) (haz : a ≠ z) (v : V) :
    Odd (G.degree v) ↔ v = a ∨ v = z := by
  have hp := h.degree_mod_two v
  rw [Nat.odd_iff]
  by_cases h₁ : v = a <;> by_cases h₂ : v = z <;> simp_all

end Degree
end ExactPath.EulerState.EdgeIndexedGraph

namespace ExactPath.EulerState

/-- Regression example: two distinct requests at the same folded rank form a
closed two-edge trail.  The equal ranks do not collapse the two request IDs. -/
theorem parallel_pair_complete_history {b : ℤ} (hb : 0 < b) (l₀ : ℤ) :
    IsCompleteHistory b (fun _ : Bool => l₀) l₀ [false, true] l₀ := by
  refine ⟨?_, by simp, ?_⟩
  · apply History.cons (m := l₀ - b)
    · exact Or.inl ⟨by omega, by omega, rfl⟩
    · apply History.cons (m := l₀)
      · exact Or.inr ⟨by omega, by omega, by omega⟩
      · exact .nil _
  · intro i
    cases i <;> simp

/-- The multigraph in the numeric model has no loops, even with parallel edges. -/
theorem requestGraph_no_loops {ι : Type*} (b l₀ : ℤ) (x : ι → ℤ) (i : ι) :
    (requestGraph b l₀ x).first i ≠ (requestGraph b l₀ x).second i := by
  dsimp [requestGraph]
  omega

end ExactPath.EulerState
