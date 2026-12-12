import ExactPath.OrderedAsymptoticWholeHost

/-! # Arbitrary-host ordered-site finite exceptions (source Theorem 5) -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree)
  [Fintype (quotient G (originalCut G S)).edgeSet]
  (D : Data (quotient G (originalCut G S))) (eta : ℝ)

/-- All but finitely many admissible actual subdivision vectors yield alpha
labelings. No restriction is placed on host branching or number of sites. -/
theorem orderedExceptions_finite (heta : 0<eta) :
    (orderedExceptions G (canonicalOrientation G) S hG D eta).Finite := by
  classical
  suffices hall : ∀n : ℕ,∀ (W : Type) [Fintype W] (H : SimpleGraph W) [Fintype H.edgeSet]
      (T : Set H.edgeSet) (hH : H.IsTree) [Fintype (quotient H (originalCut H T)).edgeSet]
      (A : Data (quotient H (originalCut H T))), Nat.card T=n →
      (orderedExceptions H (canonicalOrientation H) T hH A eta).Finite from
    hall (Nat.card S) V G S hG D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H _ T hH _ A hcard
    have hsmall : SmallerOrdered H T eta := by
      intro X _ J _ U hJ _ B hU
      exact ih (Nat.card U) (by omega) X J U hJ B rfl
    by_contra hinfinite
    obtain ⟨N,hN⟩ := exists_orderedNormalizedBad H T hH A eta (by linarith) hsmall hinfinite
    exact ordered_normalizedBad_impossible H T hH A eta N heta hsmall hN

/-- The user's positive replacement lengths, with each unselected host edge
retained at length one and the literal full subdivision as target. -/
def orderedPositiveExceptions : Set (G.edgeSet → ℕ) :=
  {L | (∀e,0<L e) ∧ (∀e,e∉S → L e=1) ∧
    D.RelativeMargin eta (patternValue G hG (originalCut G S) (originalCut_subset G S)
      (fun e => (L e:ℝ))) ∧ ¬Alpha (full G L)}

 theorem ordered_positive_exceptions_finite (heta : 0<eta) :
    (orderedPositiveExceptions G S hG D eta).Finite := by
  apply Set.Finite.of_injOn (f := fun L e => L e-1) _ _ (orderedExceptions_finite G S hG D eta heta)
  · intro L hL
    refine ⟨⟨fun e he => by change L e-1=0; rw [hL.2.1 e he],hL.2.2.2⟩,?_⟩
    have heq : (fun e => ((L e-1+1:ℕ):ℝ))=(fun e => (L e:ℝ)) := by
      funext e
      have := hL.1 e
      congr 1
      omega
    change D.RelativeMargin eta (patternValue G hG (originalCut G S) (originalCut_subset G S)
      (fun e => ((L e-1+1:ℕ):ℝ)))
    rw [heq]
    exact hL.2.2.1
  · intro L hL M hM heq
    funext e
    have he := congrFun heq e
    have := hL.1 e
    have := hM.1 e
    dsimp only at he
    omega

/-- A single threshold on total inserted vertices suffices for every positive
length vector obeying the fixed rooted side orders and relative margin. -/
theorem ordered_positive_length_threshold (heta : 0<eta) :
    ∃N : ℕ,∀L : G.edgeSet → ℕ,(∀e,0<L e) → (∀e,e∉S → L e=1) →
      D.RelativeMargin eta (patternValue G hG (originalCut G S) (originalCut_subset G S)
        (fun e => (L e:ℝ))) → N≤∑e,(L e-1) → Alpha (full G L) := by
  classical
  let hf := ordered_positive_exceptions_finite G S hG D eta heta
  let f := hf.toFinset
  refine ⟨f.sup (fun L => ∑e,(L e-1))+1,?_⟩
  intro L hpos hoff hmargin htotal
  by_contra hbad
  have hm : L∈f := hf.mem_toFinset.mpr ⟨hpos,hoff,hmargin,hbad⟩
  have hb := Finset.le_sup (f := fun L => ∑e,(L e-1)) hm
  change (∑e,(L e-1)) ≤ f.sup (fun L => ∑e,(L e-1)) at hb
  omega

end ExactPath.OrderedPattern
