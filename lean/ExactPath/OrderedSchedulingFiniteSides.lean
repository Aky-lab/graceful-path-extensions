import ExactPath.OrderedSchedulingReconstruction

/-! # Finite root/side search and the subcubic eight-assignment bound -/
namespace ExactPath.OrderedPattern.Scheduling
variable {V : Type} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {r : V} (E : RootedEdgeEncoding G r)

include E in
/-- A root-side assignment is uniquely determined by its values on edges
incident to the root. This follows from actual parent incidence. -/
theorem side_eq_of_root_edges (s t : G.edgeSet → Bool)
    (hs : RootSides G r s) (ht : RootSides G r t)
    (heq : ∀ e : G.edgeSet, r ∈ e.val → s e = t e) : s = t := by
  have h : ∀ n v (hv : v ≠ r), E.rank v = n → s (E.edge ⟨v,hv⟩) = t (E.edge ⟨v,hv⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hn
      by_cases hp : E.parent v = r
      · apply heq
        simp [RootedEdgeEncoding.edge, hp]
      · have hind := ih (E.rank (E.parent v)) (hn ▸ E.parent_lt v hv) (E.parent v) hp rfl
        have h1 := hs (E.edge ⟨v,hv⟩) (E.edge ⟨E.parent v,hp⟩) (E.parent v)
          (by simp [RootedEdgeEncoding.edge]) (by simp [RootedEdgeEncoding.edge]) hp
        have h2 := ht (E.edge ⟨v,hv⟩) (E.edge ⟨E.parent v,hp⟩) (E.parent v)
          (by simp [RootedEdgeEncoding.edge]) (by simp [RootedEdgeEncoding.edge]) hp
        exact h1.trans (hind.trans h2.symm)
  funext e
  obtain ⟨a, rfl⟩ := E.edge_surjective e
  exact h _ a.val a.property rfl

/-- All allowed actual branch partitions, without an edge-order component. -/
def SideChoice (G : SimpleGraph V) (r : V) :=
  { side : G.edgeSet → Bool // RootSides G r side }

noncomputable instance : Fintype (SideChoice G r) := by
  classical
  unfold SideChoice
  infer_instance

variable [DecidableEq V] [DecidableRel G.Adj]

def rootRestriction (s : SideChoice G r) : G.incidenceSet r → Bool :=
  fun e => s.val ⟨e.val, e.property.1⟩

include E in
 theorem rootRestriction_injective : Function.Injective (rootRestriction (G := G) (r := r)) := by
  intro s t h
  apply Subtype.ext
  apply side_eq_of_root_edges E s.val t.val s.property t.property
  intro e he
  exact congrFun h ⟨e.val, (G.edge_mem_incidenceSet_iff).mpr he⟩

include E in
/-- No more than one Boolean choice per root branch is possible. -/
theorem sideChoice_card_le : Fintype.card (SideChoice G r) ≤ 2 ^ G.degree r := by
  have h := Fintype.card_le_of_injective _ (rootRestriction_injective E)
  simpa only [Fintype.card_fun, Fintype.card_bool, G.card_incidenceSet_eq_degree] using h

include E in
/-- In a subcubic actual tree there are at most eight side assignments per root. -/
theorem sideChoice_card_le_eight (hdegree : G.degree r ≤ 3) :
    Fintype.card (SideChoice G r) ≤ 8 := by
  calc
    Fintype.card (SideChoice G r) ≤ 2 ^ G.degree r := sideChoice_card_le E
    _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hdegree
    _ = 8 := by norm_num

/-- The complete root/side search space is finite; ranks are not enumerated. -/
def RootSideChoice (G : SimpleGraph V) := (r : V) × SideChoice G r

noncomputable instance : Fintype (RootSideChoice G) := by
  classical
  unfold RootSideChoice
  infer_instance

 theorem rootSideChoice_card_le (hG : G.IsTree) (hdegree : ∀ r, G.degree r ≤ 3) :
    Fintype.card (RootSideChoice G) ≤ 8 * Fintype.card V := by
  classical
  change Fintype.card ((r : V) × SideChoice G r) ≤ _
  rw [Fintype.card_sigma]
  calc
    ∑ r, Fintype.card (SideChoice G r) ≤ ∑ _r : V, 8 := by
      apply Finset.sum_le_sum
      intro r _
      exact sideChoice_card_le_eight (exists_rootedEdgeEncoding G r hG).some (hdegree r)
    _ = 8 * Fintype.card V := by simp [Nat.mul_comm]

end ExactPath.OrderedPattern.Scheduling
