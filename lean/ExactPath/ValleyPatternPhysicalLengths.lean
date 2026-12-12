import ExactPath.ValleyPatternTheorem

/-! # The valley theorem stated directly in positive physical edge lengths -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption
open scoped BigOperators
variable {V : Type} [Finite V] (G : SimpleGraph V) (S : Set G.edgeSet) (hG : G.IsTree)

/-- The literal replacement length on an original host edge. -/
noncomputable def edgeLengthWeight (L : G.edgeSet → ℕ) : Sym2 V → ℝ := by
  classical
  exact fun e => if he : e∈G.edgeSet then (L ⟨e,he⟩:ℝ) else 0

 theorem physicalWeight_of_positive_lengths (L : G.edgeSet → ℕ) (hp : ∀ e,0<L e) :
    physicalWeight G (fun e => L e-1) = edgeLengthWeight G L := by
  classical
  funext e
  unfold physicalWeight edgeLengthWeight
  split_ifs with he
  · have hn : L ⟨e,he⟩-1+1=L ⟨e,he⟩ := Nat.sub_add_cancel (hp ⟨e,he⟩)
    exact congrArg (fun n : ℕ => (n:ℝ)) hn
  · rfl

/-- Original source hypotheses read directly from the actual positive
replacement lengths, in canonical attachment order on the actual quotient. -/
noncomputable def LengthsAdmissible (P : HostPattern G S) (L : G.edgeSet → ℕ) : Prop := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  exact P.Admissible (quotient G (originalCut G S))
    (quotient_isTree G (originalCut G S) hG (originalCut_subset G S))
    (quotientRawWeight G (originalCut G S) hG.isAcyclic (originalCut_subset G S) (edgeLengthWeight G L))

 theorem lengthsAdmissible_iff (P : HostPattern G S) (L : G.edgeSet → ℕ)
    (hp : ∀ e,0<L e) :
    LengthsAdmissible G S hG P L ↔ CountsAdmissible G S hG P (fun e => L e-1) := by
  unfold LengthsAdmissible CountsAdmissible patternWeight
  rw [physicalWeight_of_positive_lengths G L hp]

/-- The original valley-spine theorem for literal positive-length full
subdivisions, with a single threshold on the total inserted vertices. -/
theorem physical_lengths_threshold [Fintype G.edgeSet] (P : HostPattern G S) :
    ∃ N : ℕ,∀ L : G.edgeSet → ℕ,(∀ e,0<L e) → (∀ e,e∉S → L e=1) →
      LengthsAdmissible G S hG P L → N≤∑ e,(L e-1) → Alpha (full G L) := by
  obtain ⟨N,hN⟩ := positive_lengths_threshold G S hG P
  exact ⟨N,fun L hp hs ha ht => hN L hp hs ((lengthsAdmissible_iff G S hG P L hp).mp ha) ht⟩

end ExactPath.ValleyPattern
