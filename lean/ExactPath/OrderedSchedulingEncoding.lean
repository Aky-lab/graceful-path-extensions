import ExactPath.OrderedSchedulingReachability

/-! # Computing incoming parents from bare finite tree adjacency -/
namespace ExactPath.OrderedPattern.Scheduling
variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)

/-- An incoming neighbor lies in the root component after its edge is deleted. -/
def Incoming (v w : V) : Prop :=
  G.Adj v w ∧ reachableBool (G.deleteEdges {s(v,w)}) r w = true

instance incomingDecidable (v w : V) : Decidable (Incoming G r v w) := by
  unfold Incoming; infer_instance

 theorem incoming_iff_parent (E : RootedEdgeEncoding G r) (v w : V) (hv : v ≠ r) :
    Incoming G r v w ↔ E.parent v = w := by
  rw [Incoming, reachableBool_iff]
  constructor
  · rintro ⟨hvw,hrw⟩
    rcases (E.adj_iff v w).mp hvw with ⟨_,hp⟩ | ⟨hw,hp⟩
    · exact hp
    · have he : (E.edge ⟨w,hw⟩).val = s(v,w) := by simp [RootedEdgeEncoding.edge,hp]
      rw [← he, deleted_reachable_iff_not_ancestor E ⟨w,hw⟩ w] at hrw
      exact (hrw (.refl)).elim
  · intro hp
    subst w
    refine ⟨(E.parent_adj hv).symm, ?_⟩
    have he : (E.edge ⟨v,hv⟩).val = s(v,E.parent v) := Sym2.eq_swap
    rw [← he, deleted_reachable_iff_not_ancestor E ⟨v,hv⟩ (E.parent v)]
    intro h
    have hr : E.rank v ≤ E.rank (E.parent v) := E.ancestor_rank_le h
    have := E.parent_lt v hv
    omega

 theorem incoming_unique (hG : G.IsTree) (v : V) (hv : v ≠ r) :
    ∃! w, Incoming G r v w := by
  obtain ⟨E⟩ := exists_rootedEdgeEncoding G r hG
  exact ⟨E.parent v, (incoming_iff_parent G r E v _ hv).mpr rfl,
    fun w hw => ((incoming_iff_parent G r E v w hv).mp hw).symm⟩

/-- Finite decidable unique search. The abstract encoding used to prove
uniqueness occurs only in proof fields, not in this computation. -/
def parentExec (hG : G.IsTree) (v : V) : V :=
  if hv : v = r then r
  else Fintype.choose (Incoming G r v) (incoming_unique G r hG v hv)

 theorem parentExec_eq (hG : G.IsTree) (E : RootedEdgeEncoding G r) (v : V) :
    parentExec G r hG v = E.parent v := by
  unfold parentExec
  split_ifs with hv
  · subst v; exact E.parent_root.symm
  · exact ((incoming_iff_parent G r E v _ hv).mp
      (Fintype.choose_spec (Incoming G r v) (incoming_unique G r hG v hv))).symm

/-- Vertex ancestry is decided by the actual parent edge cut. -/
def ancestryBool (hG : G.IsTree) (a v : V) : Bool :=
  if a = r then true
  else !(reachableBool (G.deleteEdges {s(parentExec G r hG a,a)}) r v)

 theorem ancestryBool_iff (hG : G.IsTree) (E : RootedEdgeEncoding G r) (a v : V) :
    ancestryBool G r hG a v = true ↔ E.Ancestor a v := by
  unfold ancestryBool
  split_ifs with ha
  · subst a; exact ⟨fun _ => E.root_ancestor v, fun _ => rfl⟩
  · rw [parentExec_eq G r hG E]
    change Bool.not (reachableBool (G.deleteEdges {(E.edge ⟨a,ha⟩).val}) r v) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, reachableBool_iff,
      deleted_reachable_iff_not_ancestor E ⟨a,ha⟩ v]
    simp

def ancestorCount (hG : G.IsTree) (v : V) : ℕ :=
  (Finset.univ.filter (fun a => ancestryBool G r hG a v = true)).card

 theorem ancestorCount_parent_lt (hG : G.IsTree) (E : RootedEdgeEncoding G r)
    (v : V) (hv : v ≠ r) :
    ancestorCount G r hG (E.parent v) < ancestorCount G r hG v := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ancestryBool_iff G r hG E] at *
    exact ha.tail ⟨hv,rfl⟩
  · intro he
    have hm : v ∈ Finset.univ.filter (fun a => ancestryBool G r hG a v = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ancestryBool_iff G r hG E]
      exact .refl
    rw [← he] at hm
    have ha := (ancestryBool_iff G r hG E v (E.parent v)).mp (Finset.mem_filter.mp hm).2
    have := E.ancestor_rank_le ha
    have := E.parent_lt v hv
    omega

end ExactPath.OrderedPattern.Scheduling
