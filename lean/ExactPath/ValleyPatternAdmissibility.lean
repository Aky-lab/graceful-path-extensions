import ExactPath.ValleyPatternClass
import ExactPath.ComponentAbsorptionPatternIso
import ExactPath.ComponentAbsorptionExceptions

/-! # Exact constrained exception sets on arbitrary original finite hosts -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Actual positive replacement-edge lengths, derived from interior counts.
Values off the original edge set are irrelevant and set to zero. -/
noncomputable def physicalWeight (k : G.edgeSet → ℕ) : Sym2 V → ℝ := by
  classical
  exact fun e => if he : e ∈ G.edgeSet then ((k ⟨e,he⟩+1:ℕ):ℝ) else 0

@[simp] theorem physicalWeight_edge (k : G.edgeSet → ℕ) (e : G.edgeSet) :
    physicalWeight G k e.val = ((k e+1:ℕ):ℝ) := by
  classical
  simp only [physicalWeight,dif_pos e.property]

variable (S : Set G.edgeSet)
abbrev HostPattern := LeafSpine (quotient G (originalCut G S))

variable [Finite V] (hG : G.IsTree)

/-- Exact lengths on the actual designated-edge quotient, via its derived
selected-edge bijection. No quotient length assignment is supplied. -/
noncomputable def patternWeight (k : G.edgeSet → ℕ) : Sym2 (Component G (originalCut G S)) → ℝ := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  exact quotientRawWeight G (originalCut G S) hG.isAcyclic (originalCut_subset G S) (physicalWeight G k)

/-- A fixed source pattern constrains the literal subdivision count vector. -/
noncomputable def CountsAdmissible (P : HostPattern G S) (k : G.edgeSet → ℕ) : Prop := by
  classical
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  exact P.Admissible (quotient G (originalCut G S))
    (quotient_isTree G (originalCut G S) hG (originalCut_subset G S)) (patternWeight G S hG k)

/-- Only counterexamples satisfying the original valley and guard restrictions
belong to the constrained exception set. -/
noncomputable def valleyExceptions (P : HostPattern G S) : Set (G.edgeSet → ℕ) :=
  {k | k ∈ alphaExceptions G (canonicalOrientation G) S ∧ CountsAdmissible G S hG P k}

 theorem patternWeight_original (k : G.edgeSet → ℕ) {x y : V}
    (he : s(x,y) ∈ originalCut G S) :
    patternWeight G S hG k s(componentOf G (originalCut G S) x,componentOf G (originalCut G S) y) =
      physicalWeight G k s(x,y) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  exact quotientRawWeight_selected G (originalCut G S) hG.isAcyclic (originalCut_subset G S) (physicalWeight G k) he

end ExactPath.ValleyPattern
