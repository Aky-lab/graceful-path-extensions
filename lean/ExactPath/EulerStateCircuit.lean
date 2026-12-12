import ExactPath.EulerState
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-!
# Constructive circuits for even multiplicities on consecutive line edges

This file proves sufficiency directly for the edge-indexed multigraph, without
an abstract Euler-existence assumption.  The construction nests a circuit on
the remaining bins between two distinct edges of the first bin.
-/

namespace ExactPath.EulerState
universe u v

namespace EdgeIndexedGraph
variable {V : Type v} {E : Type u} {G : EdgeIndexedGraph V E}

lemma Adj.symm {e : E} {a z : V} (h : G.Adj e a z) : G.Adj e z a := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₂, h₁⟩
  · exact Or.inl ⟨h₂, h₁⟩

lemma Walk.append {a m z : V} {es fs : List E}
    (h : G.Walk a es m) (h' : G.Walk m fs z) : G.Walk a (es ++ fs) z := by
  induction h with
  | nil => exact h'
  | cons ha hw ih => exact .cons ha (ih h')

/-- Any even list of parallel edge instances can be traversed back and forth. -/
lemma parallel_even_walk {a z : V} (es : List E) (he : Even es.length)
    (ha : ∀ e ∈ es, G.Adj e a z) : G.Walk a es a := by
  induction es using List.twoStepInduction with
  | nil => exact .nil _
  | singleton e => simp at he
  | cons_cons e f es ih =>
    have he' : Even es.length := by
      rw [Nat.even_iff] at *
      simp only [List.length_cons] at he
      omega
    have hw := ih he' (fun i hi => ha i (by simp [hi]))
    exact .cons (ha e (by simp)) (.cons (ha f (by simp)).symm hw)

/-- A chain of nonempty even parallel-edge lists connecting consecutive vertices. -/
inductive EvenChain (G : EdgeIndexedGraph V E) : V → List (List E) → Prop
  | nil (a : V) : EvenChain G a []
  | cons {a z : V} {es : List E} {gs : List (List E)} :
      es ≠ [] → Even es.length → (∀ e ∈ es, G.Adj e a z) →
      EvenChain G z gs → EvenChain G a (es :: gs)

/-- Construct a closed walk using precisely the edge IDs in a chain, with their
multiplicities.  Distinctness is imposed later, not hidden in this construction. -/
theorem EvenChain.circuit {a : V} {gs : List (List E)} (h : EvenChain G a gs) :
    ∃ es, es.Perm gs.flatten ∧ G.Walk a es a := by
  induction h with
  | nil a => exact ⟨[], List.Perm.refl _, .nil _⟩
  | @cons a z es gs hne he ha hc ih =>
    obtain ⟨tour, hp, hw⟩ := ih
    cases es with
    | nil => contradiction
    | cons e es =>
      cases es with
      | nil => simp at he
      | cons f fs =>
        have hfe : Even fs.length := by
          rw [Nat.even_iff] at *
          simp only [List.length_cons] at he
          omega
        have hfw : G.Walk a fs a :=
          parallel_even_walk fs hfe (fun i hi => ha i (by simp [hi]))
        refine ⟨e :: (tour ++ f :: fs), ?_, ?_⟩
        · simp only [List.flatten_cons, List.cons_append]
          apply List.Perm.cons
          exact ((hp.append_right (f :: fs)).trans List.perm_append_comm)
        · exact .cons (ha e (by simp))
            (hw.append (.cons (ha f (by simp)).symm hfw))

end EdgeIndexedGraph
end ExactPath.EulerState

namespace ExactPath.EulerState
universe u v
namespace EdgeIndexedGraph
variable {V : Type v} {E : Type u} {G : EdgeIndexedGraph V E}

/-- Splitting a walk at either endpoint of any used edge. -/
theorem Walk.split_at_incident {a z v : V} {es : List E} (hw : G.Walk a es z)
    (e : E) (he : e ∈ es) (hv : v = G.first e ∨ v = G.second e) :
    ∃ before after, es = before ++ after ∧ G.Walk a before v ∧ G.Walk v after z := by
  induction hw with
  | nil => simp at he
  | @cons a m z e' es ha hw ih =>
    rcases List.mem_cons.1 he with h | he
    · subst e'
      have hv' : v = a ∨ v = m := by
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv
        · exact hv.symm
      rcases hv' with rfl | rfl
      · exact ⟨[], e :: es, rfl, .nil _, .cons ha hw⟩
      · exact ⟨[e], es, rfl, .cons ha (.nil _), hw⟩
    · obtain ⟨before, after, hes, hpre, hpost⟩ := ih he
      exact ⟨e' :: before, after, by simp [hes], .cons ha hpre, hpost⟩

/-- Rotate a closed walk to an endpoint of any edge it uses. -/
theorem Walk.rebase_closed {a v : V} {es : List E} (hw : G.Walk a es a)
    (e : E) (he : e ∈ es) (hv : v = G.first e ∨ v = G.second e) :
    ∃ fs, fs.Perm es ∧ G.Walk v fs v := by
  obtain ⟨before, after, rfl, hpre, hpost⟩ := hw.split_at_incident e he hv
  exact ⟨after ++ before, List.perm_append_comm, hpost.append hpre⟩

/-- Rebase an Euler circuit without changing any of its edge instances. -/
theorem IsEulerTrail.rebase_closed {a v : V} {es : List E}
    (h : G.IsEulerTrail a es a) (e : E)
    (hv : v = G.first e ∨ v = G.second e) :
    ∃ fs, G.IsEulerTrail v fs v := by
  obtain ⟨fs, hp, hw⟩ := h.1.rebase_closed e (h.2.2 e) hv
  exact ⟨fs, hw, hp.nodup_iff.2 h.2.1, fun e => hp.mem_iff.2 (h.2.2 e)⟩

end EdgeIndexedGraph

/-- The line multigraph with one named edge at each requested bin. -/
def lineGraph {E : Type u} (q : E → ℤ) : EdgeIndexedGraph ℤ E where
  first := q
  second e := q e - 1

/-- A finite array of positive even edge buckets on consecutive bins is an
`EvenChain`; every entry of a bucket remains an individual edge ID. -/
theorem evenChain_ofFn {E : Type u} (q : E → ℤ) (n : ℕ) (a : ℤ)
    (groups : Fin n → List E) (hne : ∀ k, groups k ≠ [])
    (he : ∀ k, Even (groups k).length)
    (hq : ∀ k e, e ∈ groups k → q e = a + (k.val : ℤ) + 1) :
    EdgeIndexedGraph.EvenChain (lineGraph q) a (List.ofFn groups) := by
  induction n generalizing a with
  | zero =>
    simp only [List.ofFn_zero]
    exact .nil _
  | succ n ih =>
    rw [List.ofFn_succ]
    refine .cons (z := a + 1) (hne 0) (he 0) ?_ ?_
    · intro e he
      have hqe := hq 0 e he
      simp only [Fin.val_zero, Int.natCast_zero, add_zero] at hqe
      refine Or.inr ⟨?_, ?_⟩ <;> dsimp [lineGraph] <;> omega
    · apply ih (a + 1) (fun k => groups k.succ)
      · exact fun k => hne k.succ
      · exact fun k => he k.succ
      · intro k e he
        have hh := hq k.succ e he
        simpa [Fin.val_succ, Nat.cast_add, add_assoc, add_left_comm, add_comm] using hh

end ExactPath.EulerState

namespace ExactPath.EulerState
universe u

/-- An explicit array of consecutive, nonempty, even buckets of distinct edge
IDs provides an Euler circuit.  Coverage and disjointness concern IDs, not bins. -/
theorem exists_euler_circuit_of_groups {E : Type u} (q : E → ℤ)
    (n : ℕ) (a root : ℤ) (groups : Fin n → List E)
    (hne : ∀ k, groups k ≠ []) (he : ∀ k, Even (groups k).length)
    (hnd : ∀ k, (groups k).Nodup)
    (hq : ∀ k e, e ∈ groups k → q e = a + (k.val : ℤ) + 1)
    (hcover : ∀ e, ∃ k, e ∈ groups k)
    (hroot : ∃ e, root = q e ∨ root = q e - 1) :
    ∃ es, (lineGraph q).IsEulerTrail root es root := by
  have hc := evenChain_ofFn q n a groups hne he hq
  obtain ⟨es, hp, hw⟩ := hc.circuit
  have hflat : (List.ofFn groups).flatten.Nodup := by
    apply List.nodup_flatten.2
    constructor
    · intro g hg
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hg
      exact hnd k
    · apply List.pairwise_ofFn.2
      intro i j hij
      apply List.disjoint_left.2
      intro e hei hej
      have hqi := hq i e hei
      have hqj := hq j e hej
      have hij' : i.val < j.val := hij
      omega
  have hall : ∀ e, e ∈ es := by
    intro e
    obtain ⟨k, hk⟩ := hcover e
    apply hp.mem_iff.2
    exact List.mem_flatten.2 ⟨groups k, List.mem_ofFn.2 ⟨k, rfl⟩, hk⟩
  have heuler : (lineGraph q).IsEulerTrail a es a :=
    ⟨hw, hp.nodup_iff.2 hflat, hall⟩
  obtain ⟨e, he⟩ := hroot
  exact heuler.rebase_closed e he

/-- Number of individually identified requests assigned to a bin. -/
def multiplicity {E : Type u} [Fintype E] (q : E → ℤ) (j : ℤ) : ℕ :=
  (Finset.univ.filter (fun e => q e = j)).card

/-- Canonical finite list of the edge IDs assigned to a bin. -/
noncomputable def bucket {E : Type u} [Fintype E] (q : E → ℤ) (j : ℤ) : List E :=
  (Finset.univ.filter (fun e => q e = j)).toList

@[simp] theorem mem_bucket {E : Type u} [Fintype E] (q : E → ℤ) (j : ℤ) (e : E) :
    e ∈ bucket q j ↔ q e = j := by
  simp [bucket]

@[simp] theorem length_bucket {E : Type u} [Fintype E] (q : E → ℤ) (j : ℤ) :
    (bucket q j).length = multiplicity q j := by
  simp [bucket, multiplicity]

/-- Sufficient Euler-circuit criterion for an actual finite line multigraph.

All occupied bins are exactly `a+1, ..., a+n`, each has positive even
multiplicity, and the chosen root is incident to an occupied edge.  Every edge
ID is retained.  The proof constructs the circuit and does not invoke an
Euler-existence provider.  Empty graphs are handled by `empty_instance`. -/
theorem exists_euler_circuit_of_even_interval {E : Type u} [Fintype E]
    (q : E → ℤ) (n : ℕ) (a root : ℤ)
    (hbounded : ∀ e, a < q e ∧ q e ≤ a + (n : ℤ))
    (hpositive : ∀ k : Fin n, 0 < multiplicity q (a + (k.val : ℤ) + 1))
    (heven : ∀ k : Fin n, Even (multiplicity q (a + (k.val : ℤ) + 1)))
    (hroot : ∃ e, root = q e ∨ root = q e - 1) :
    ∃ es, (lineGraph q).IsEulerTrail root es root := by
  apply exists_euler_circuit_of_groups q n a root
    (fun k => bucket q (a + (k.val : ℤ) + 1))
  · intro k hk
    have hz : (bucket q (a + (k.val : ℤ) + 1)).length = 0 := by rw [hk]; rfl
    rw [length_bucket] at hz
    have hp := hpositive k
    omega
  · intro k
    simpa using heven k
  · intro k
    exact Finset.nodup_toList _
  · intro k e he
    exact (mem_bucket _ _ _).1 he
  · intro e
    have hb := hbounded e
    have hk : (q e - a - 1).toNat < n := by omega
    refine ⟨⟨(q e - a - 1).toNat, hk⟩, ?_⟩
    rw [mem_bucket]
    dsimp
    omega
  · exact hroot

/-- The sufficient criterion specialized to the bins of the insertion model. -/
theorem exists_complete_history_of_even_interval {ι : Type u} [Fintype ι]
    {b : ℤ} (hb : 0 < b) (l₀ : ℤ) (x : ι → ℤ) (n : ℕ) (a : ℤ)
    (hbounded : ∀ i, a < bin b l₀ (x i) ∧ bin b l₀ (x i) ≤ a + (n : ℤ))
    (hpositive : ∀ k : Fin n,
      0 < multiplicity (fun i => bin b l₀ (x i)) (a + (k.val : ℤ) + 1))
    (heven : ∀ k : Fin n,
      Even (multiplicity (fun i => bin b l₀ (x i)) (a + (k.val : ℤ) + 1)))
    (hroot : ∃ i, bin b l₀ (x i) = 0 ∨ bin b l₀ (x i) = 1) :
    ∃ is, IsCompleteHistory b x l₀ is l₀ := by
  obtain ⟨is, hi⟩ := exists_euler_circuit_of_even_interval
    (fun i => bin b l₀ (x i)) n a 0 hbounded hpositive heven (by
      obtain ⟨i, hi⟩ := hroot
      refine ⟨i, ?_⟩
      change 0 = bin b l₀ (x i) ∨ 0 = bin b l₀ (x i) - 1
      omega)
  have hh := (complete_history_iff_euler_trail hb l₀ x is 0 0).2 hi
  exact ⟨is, by simpa using hh⟩

end ExactPath.EulerState
