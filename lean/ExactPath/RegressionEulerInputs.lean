import ExactPath.RegressionDomainCounts
import ExactPath.EulerLineCriterionGraph
import Mathlib.Data.Multiset.Sort

/-! Universal verification of every input in the literal 3,120-case Euler
regression domain. The theorem is stronger than the sampled Walecki path cores:
it applies to every alpha-labeled tree of each tested order. -/
namespace ExactPath.RegressionClaims
open EvenInsertion

/-- The sorted request list is the canonical multiset representative used by
combinations-with-replacement; repeated parents remain separate request IDs. -/
def eulerRequests (x : EulerInputs) : List (Fin (x.1.val+2)) :=
  (x.2.2.2 : Multiset (Fin (x.1.val+2))).sort (·≤·)

 theorem eulerRequests_length (x : EulerInputs) :
    (eulerRequests x).length=x.2.2.1.val+1 := by simp [eulerRequests]

 theorem eulerRequests_multiset (x : EulerInputs) :
    (eulerRequests x : Multiset (Fin (x.1.val+2)))=x.2.2.2 := by
  simp [eulerRequests]

noncomputable def eulerParent (x : EulerInputs) {V : Type} {G : SimpleGraph V}
    (f : AlphaLabeling G (x.1.val+1)) : Fin (x.2.2.1.val+1) → V := fun i =>
  f.label.symm ⟨((eulerRequests x).get ⟨i.val,by rw [eulerRequests_length];exact i.isLt⟩).val,
    by have h := ((eulerRequests x).get ⟨i.val,by rw [eulerRequests_length];exact i.isLt⟩).isLt
       omega⟩

/-- All 3,120 input predictions equal actual complete-insertion-history
existence. This is about the specified insertion scheme, not necessity for
unrestricted gracefulness of its final abstract tree. -/
theorem euler_every_test_exact (x : EulerInputs) {V : Type} {G : SimpleGraph V}
    (f : AlphaLabeling G (x.1.val+1)) (hG : G.IsTree) :
    let b := x.2.1.val+1
    let C : Core b V := alphaCore f hG
    let parent := eulerParent x f
    let q : Fin (x.2.2.1.val+1) → ℤ := fun i =>
      EulerState.bin (b:ℤ) C.physical (C.rank (parent i))
    (∃ is z, C.CompleteHistory (by omega) parent is z) ↔
      EulerState.ConsecutiveBins q ∧ (∃ i,q i=0 ∨ q i=1) ∧
        ((∀ v,Even (EulerState.multiplicity q v+EulerState.multiplicity q (v+1))) ∨
          ∃ t,(0:ℤ)≠t ∧ ∀ v,
            Odd (EulerState.multiplicity q v+EulerState.multiplicity q (v+1)) ↔
              v=0 ∨ v=t) := by
  dsimp only
  have h := (alphaCore (b:=x.2.1.val+1) f hG).exists_complete_history_iff_support_multiplicity
    (by omega) (eulerParent x f)
  have hn : ¬IsEmpty (Fin (x.2.2.1.val+1)) := fun he => he.false 0
  simpa only [hn,false_or] using h

/-- The exact Walecki path orders used by the regression are alpha labelings;
the alternating rank formula is stated on the original path positions. -/
theorem walecki_regression_order (n : ℕ) (hn : 0<n) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph n) (n-1),
      f.cut=(n+1)/2 ∧ ∀ i : Fin n,
        (f.label i).val=if i.val%2=0 then i.val/2 else n-1-i.val/2 := by
  have hbal : (n+1)/2=n/2 ∨ (n+1)/2=n/2+1 := by omega
  have hsize : (n+1)/2+n/2=n := by omega
  have main : ∀ hp : 0<(n+1)/2+n/2,
      ∃ f : AlphaLabeling (SimpleGraph.pathGraph ((n+1)/2+n/2))
          ((n+1)/2+n/2-1),
        f.cut=(n+1)/2 ∧ ∀ i : Fin ((n+1)/2+n/2),
          (f.label i).val=if i.val%2=0 then i.val/2 else
            (n+1)/2+n/2-1-i.val/2 := by
    intro hp
    let h := IsAlphaPathOrder.walecki hbal
    let I := h.toAlphaIndexing hp
    refine ⟨I.toAlphaLabeling,rfl,?_⟩
    intro i
    have hi := h.toAlphaIndexing_index hp i
    have hs := h.toAlphaIndexing_isLeft hp i
    change (classRankEquiv _ _ (I.vertex i)).val=_
    change classIndex (I.vertex i)=i.val/2 at hi
    change (I.vertex i).isLeft=decide (i.val%2=0) at hs
    cases he : I.vertex i with
    | inl j =>
      have hm : i.val%2=0 := by simpa [he] using hs.symm
      simpa [he,hm,classIndex] using hi
    | inr j =>
      have hm : ¬i.val%2=0 := by simpa [he] using hs.symm
      simp only [hm,if_false,classRank_inr]
      simpa [he,classIndex] using congrArg (fun t => (n+1)/2+n/2-1-t) hi
  rw [hsize] at main
  exact main hn

end ExactPath.RegressionClaims
