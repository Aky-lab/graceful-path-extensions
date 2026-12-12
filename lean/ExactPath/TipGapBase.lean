import ExactPath.RegularGap
import Mathlib.Data.List.Permutation

/-! Finite certificates for literal, order-preserving tip insertion.
The four leaves at vertex `0` are kept as named vertices in `tenGraph`.
Only their permutation is removed from the computational representation. -/
namespace ExactPath.TipGap

abbrev Core := Fin 6 → Fin 10

def tenEdge (i : Fin 9) : Sym2 (Fin 10) :=
  ![s(0,1), s(1,2), s(1,3), s(2,4), s(3,5),
    s(0,6), s(0,7), s(0,8), s(0,9)] i

def tenGraph : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet (Set.range tenEdge)

instance : DecidableRel tenGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((∃ i, tenEdge i = s(x,y)) ∧ x ≠ y))

theorem tenEdge_injective : Function.Injective tenEdge := by decide

theorem tenEdge_mem (i : Fin 9) : tenEdge i ∈ tenGraph.edgeSet := by
  rw [tenGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨i, rfl⟩, by fin_cases i <;> decide⟩

noncomputable def tenEdgeEquiv : Fin 9 ≃ tenGraph.edgeSet :=
  Equiv.ofBijective (fun i => ⟨tenEdge i, tenEdge_mem i⟩) ⟨
    fun _ _ h => tenEdge_injective (congrArg Subtype.val h), by
    rintro ⟨e, he⟩
    have h : e ∈ Set.range tenEdge := by
      rw [tenGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
      exact he.1
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Subtype.ext hi⟩⟩

def coreOf (f : Fin 10 → Fin 10) : Core := fun i => f (Fin.castAdd 4 i)

def coreVertices (c : Core) : List (Fin 10) := List.ofFn c

def leafRanks (c : Core) : List (Fin 10) :=
  (List.finRange 10).filter (fun x => x ∉ coreVertices c)

def coreLengths (c : Core) (φ : ℕ → ℕ) : List ℕ :=
  [Nat.dist (φ (c 0)) (φ (c 1)), Nat.dist (φ (c 1)) (φ (c 2)),
   Nat.dist (φ (c 1)) (φ (c 3)), Nat.dist (φ (c 2)) (φ (c 4)),
   Nat.dist (φ (c 3)) (φ (c 5))]

def oldLengths (c : Core) (φ : ℕ → ℕ) : List ℕ :=
  coreLengths c φ ++ (leafRanks c).map (fun (v : Fin 10) => Nat.dist (φ (c 0)) (φ v))

/-- Exact ordinary graceful palette for the nine old edges. -/
def CoreGraceful (c : Core) : Prop :=
  (coreVertices c).Nodup ∧ (oldLengths c id).Nodup

instance (c : Core) : Decidable (CoreGraceful c) := by unfold CoreGraceful; infer_instance

def namedLeaves (f : Fin 10 → Fin 10) : List (Fin 10) :=
  [f 6, f 7, f 8, f 9]

theorem leafRanks_perm (f : Fin 10 ≃ Fin 10) :
    (leafRanks (coreOf f)).Perm (namedLeaves f) := by
  apply (List.perm_ext_iff_of_nodup ?_ ?_).mpr
  · intro x
    simp only [leafRanks, List.mem_filter, List.mem_finRange, true_and,
      coreVertices, List.mem_ofFn, coreOf, namedLeaves, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq]
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := f.surjective x
      fin_cases v <;> simp_all [Fin.exists_fin_succ]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        rintro ⟨v, hv⟩ <;> have hv' := f.injective hv <;> fin_cases v <;> simp_all
  · exact (List.nodup_finRange 10).filter _
  · simp [namedLeaves, f.injective.eq_iff]

/-- Every actual graph labeling yields the same edge inventory, independently
of how the four interchangeable leaf names were assigned. -/
theorem oldLengths_perm (f : Fin 10 ≃ Fin 10) (φ : ℕ → ℕ) :
    (oldLengths (coreOf f) φ).Perm
      (List.ofFn (fun i : Fin 9 => edgeLength (fun v => φ (f v)) (tenEdge i))) := by
  have h := (leafRanks_perm f).map (fun (v : Fin 10) => Nat.dist (φ (f 0)) (φ v))
  simpa [oldLengths, coreLengths, coreOf, namedLeaves, tenEdge, List.ofFn_succ]
    using h.append_left (coreLengths (coreOf f) φ)

theorem oldLengths_nodup (f : Fin 10 ≃ Fin 10) (φ : ℕ → ℕ)
    (h : Function.Injective (fun e : tenGraph.edgeSet =>
      edgeLength (fun v => φ (f v)) e.val)) :
    (oldLengths (coreOf f) φ).Nodup := by
  apply (oldLengths_perm f φ).nodup_iff.mpr
  rw [List.nodup_ofFn]
  intro i j hij
  exact tenEdgeEquiv.injective (h hij)

theorem graceful_core (f : GracefulLabeling tenGraph 9) : CoreGraceful (coreOf f.label) := by
  constructor
  · rw [coreVertices, List.nodup_ofFn]
    exact f.label.injective.comp (Fin.castAdd_injective 6 4)
  · apply oldLengths_nodup
    intro e e' h
    apply f.colors.injective
    apply Fin.ext
    have h1 := f.edge_length e
    have h2 := f.edge_length e'
    change edgeLength (fun v => (f.label v).val) e.val =
      edgeLength (fun v => (f.label v).val) e'.val at h
    omega

end ExactPath.TipGap
