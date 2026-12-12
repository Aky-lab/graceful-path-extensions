import ExactPath.StarPairArmEuler
import ExactPath.StarPairArmOrder

/-! Exact two-edge arms on a star, with arbitrary named leaves and request IDs. -/
namespace ExactPath.StarPairArm
universe u

/-- The requested graph: each request `(x,k)` adds its own two new vertices at
original leaf `x`; the center has no requests. -/
def graph {L : Type u} (count : L → ℕ) :=
  Pendant.graph (star L)
    (fun i : Σ x, Fin (count x) => some i.1) 2

/-- The paper's star exception, including zero counts.  The distinguished even
leaf is placed at rank one, odd positive counts next, even positive counts
next, unused leaves last.  The literal original leaf identities are retained
by the final graph and its complete insertion history. -/
theorem exists_order_history {L : Type u} [Fintype L]
    (count : L → ℕ) (a : L) (ha : Even (count a)) :
    ∃ (e : L ≃ Fin (Fintype.card L)) (o p : ℕ),
      (e a).val = 0 ∧ o+p+1 ≤ Fintype.card L ∧
      (∀ i : Fin (Fintype.card L), Odd (count (e.symm i)) ↔ 1 ≤ i.val ∧ i.val ≤ o) ∧
      (∀ i : Fin (Fintype.card L), 0 < count (e.symm i) ↔
        (i.val = 0 ∧ 0 < count a) ∨ (1 ≤ i.val ∧ i.val ≤ o + p)) ∧
      (∃ is z, (core e).CompleteHistory (by decide)
        (fun i : Σ x, Fin (count x) => some i.1) is z) ∧
      (graph count).IsTree ∧ Graceful (graph count) := by
  obtain ⟨e,o,p,hea,hbound,hodd,hpos⟩ :=
    StarPairArmOrder.exists_order count a ha
  have hodd' : ∀ x, Odd (count x) ↔ 1 ≤ (e x).val ∧ (e x).val ≤ o := by
    intro x
    simpa using hodd (e x)
  have hpos' : ∀ x, 0 < count x ↔
      ((e x).val=0 ∧ 0<count x) ∨ (1≤(e x).val ∧ (e x).val≤o+p) := by
    intro x
    have h := hpos (e x)
    simp only [Equiv.symm_apply_apply] at h
    constructor
    · intro hp
      rcases h.mp hp with h | h
      · exact Or.inl ⟨h.1,hp⟩
      · exact Or.inr h
    · rintro (⟨_,hp⟩ | hp)
      · exact hp
      · exact h.mpr (Or.inr hp)
  have H := (core e).graph_of_support_multiplicity (by decide)
    (fun i : Σ x, Fin (count x) => some i.1) (by
      simpa only [Nat.cast_one, core_bin] using sorted_criterion e count o p hbound hodd' hpos')
  exact ⟨e,o,p,hea,hbound,hodd,hpos,H⟩

/-- Arbitrary nonnegative arm counts at the named leaves of a star are graceful
if at least one leaf has even count.  In particular an unused leaf suffices. -/
theorem graceful {L : Type u} [Fintype L] (_hm : 2 ≤ Fintype.card L)
    (count : L → ℕ) (heven : ∃ a, Even (count a)) :
    (graph count).IsTree ∧ Graceful (graph count) := by
  obtain ⟨a,ha⟩ := heven
  obtain ⟨e,o,p,_,_,_,_,_,h⟩ := exists_order_history count a ha
  exact h

/-- An unused leaf is already an even-count witness. -/
theorem graceful_of_unused_leaf {L : Type u} [Fintype L]
    (hm : 2 ≤ Fintype.card L) (count : L → ℕ) (a : L) (ha : count a = 0) :
    (graph count).IsTree ∧ Graceful (graph count) :=
  graceful hm count ⟨a, by simp [ha]⟩

/-- The empty request family is included, rather than excluded by connectivity. -/
theorem graceful_zero {L : Type u} [Fintype L] (hm : 2 ≤ Fintype.card L) :
    (graph (fun _ : L => 0)).IsTree ∧ Graceful (graph (fun _ : L => 0)) := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := ‹Nonempty L›
  exact graceful_of_unused_leaf hm _ a rfl

/-- The final graph has the exact prescribed order, with two vertices per arm. -/
theorem card_vertices {L : Type u} [Fintype L] (count : L → ℕ) :
    Fintype.card (Pendant.Vertices (Option L) (Σ x, Fin (count x)) 2) =
      Fintype.card L + 1 + 2 * ∑ x, count x := by
  simp [Pendant.Vertices, Fintype.card_sigma, Nat.mul_comm]

/-- Exact palette size of the resulting graceful labeling. -/
theorem graceful_labeling_exact {L : Type u} [Fintype L]
    (hm : 2 ≤ Fintype.card L) (count : L → ℕ) (heven : ∃ a, Even (count a)) :
    Nonempty (GracefulLabeling (graph count)
      (Fintype.card L + 2 * ∑ x, count x)) := by
  obtain ⟨n, ⟨f⟩⟩ := (graceful hm count heven).2
  have hc := f.card_vertices
  rw [card_vertices count] at hc
  have hn : n = Fintype.card L + 2 * ∑ x, count x := by omega
  subst n
  exact ⟨f⟩

end ExactPath.StarPairArm
