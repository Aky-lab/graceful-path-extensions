import ExactPath.Basic

/-! Exhaustive executable search on a numbered finite graph.  Candidates are
finite tables; no inverse is extracted by the executable search. -/
namespace ExactPath
namespace AlphaSearch

variable {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Tables for vertex ranks, edge ranks, and a bounded separating cut. -/
abbrev Candidate := (V → Fin (n + 1)) ×
  (G.edgeSet → Fin n) × Fin (n + 2)

/-- The finite check includes both bijections, not just distinct edge lengths. -/
def Valid (c : Candidate n G) : Prop :=
  Function.Bijective c.1 ∧ Function.Bijective c.2.1 ∧
  (∀ e : G.edgeSet, edgeLength (fun x => (c.1 x).val) e.val = (c.2.1 e).val + 1) ∧
  (∀ x y, G.Adj x y →
    ((c.1 x).val < c.2.2.val ∧ c.2.2.val ≤ (c.1 y).val) ∨
    ((c.1 y).val < c.2.2.val ∧ c.2.2.val ≤ (c.1 x).val))

instance (c : Candidate n G) : Decidable (Valid n G c) := by
  unfold Valid Function.Bijective Function.Injective Function.Surjective
  infer_instance

/-- Every successful table, computed by exhaustive finite enumeration. -/
def search : Finset (Candidate n G) := Finset.univ.filter (Valid n G)

@[simp] theorem mem_search (c : Candidate n G) : c ∈ search n G ↔ Valid n G c := by
  simp [search]

/-- Classical inverses occur only in this correctness proof, not in `search`. -/
theorem valid_iff_labeling : (∃ c, Valid n G c) ↔ Nonempty (AlphaLabeling G n) := by
  classical
  constructor
  · rintro ⟨⟨f, k, t⟩, hf, hk, he, hc⟩
    exact ⟨{ label := Equiv.ofBijective f hf
             colors := Equiv.ofBijective k hk
             edge_length := he
             cut := t.val
             cut_le := by omega
             cross := fun {_ _} h => hc _ _ h }⟩
  · rintro ⟨a⟩
    refine ⟨(a.label, a.colors, ⟨a.cut, by have := a.cut_le; omega⟩), ?_⟩
    exact ⟨a.label.bijective, a.colors.bijective, a.edge_length, fun _ _ h => a.cross h⟩

theorem alpha_iff_labeling (hcard : Fintype.card V = n + 1) : Alpha G ↔ Nonempty (AlphaLabeling G n) := by
  constructor
  · rintro ⟨m, ⟨a⟩⟩
    have h := a.toGracefulLabeling.card_vertices
    rw [hcard] at h
    have : m = n := by omega
    subst m
    exact ⟨a⟩
  · exact fun h => ⟨n, h⟩

/-- A complete decision procedure for the actual graph-level `Alpha` property. -/
def hasAlpha : Bool := decide (search n G).Nonempty

theorem search_nonempty_iff (hcard : Fintype.card V = n + 1) : (search n G).Nonempty ↔ Alpha G := by
  rw [alpha_iff_labeling n G hcard, ← valid_iff_labeling]
  simp only [Finset.Nonempty, mem_search]

theorem hasAlpha_eq_true_iff (hcard : Fintype.card V = n + 1) : hasAlpha n G = true ↔ Alpha G := by
  simp [hasAlpha, search_nonempty_iff n G hcard]

end AlphaSearch
end ExactPath
