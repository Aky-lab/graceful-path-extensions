import ExactPath.FourLeafPatternAllocation
import ExactPath.DecoratedContractionMarks
import ExactPath.ComparableContractionAllocation

/-! # Corrected allocation on the literal quotient depth coordinates -/
noncomputable section
namespace ExactPath.FourLeafPattern
open Filter Asymptotics MultiscaleAllocation DecoratedContraction ComparableContraction
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I : Type} {root : I} {m h : ℕ}
    (index : {i : I // i≠root} ≃ Fin m)
    (central : {i : I // i≠root}) (k : {i : I // i≠root} → ℕ)
    (hk : ∀ e,3≤k e) (d : Piece k ≃ Fin (h+1))

theorem depth_marks_injective :
    Function.Injective (fun i => d (seedPiece central k hk i)) :=
  d.injective.comp (seedPiece_injective central k hk)

theorem depth_free_coordinates :
    ∀ g,∃ j,depthName index k d j=g ∧ ∀ i,d (seedPiece central k hk i)≠j := by
  intro g
  refine ⟨d (freePiece central k hk (index.symm g)),?_,?_⟩
  · simp only [depthName,Equiv.symm_apply_apply,freePiece,Equiv.apply_symm_apply]
  · intro i he
    exact freePiece_not_seed central k hk (index.symm g) i (d.injective he).symm

/-- Actual marked seed pieces have the requested parities; every group has
a constructed ordinary free piece. All group totals are corrected exactly. -/
theorem eventually_depth_corrected
    (order : ℕ → I → ℕ) (S : ℕ → Fin m → ℕ) (X : ℕ → ℝ)
    (C : ℕ → ℕ) (E : ℕ → ℝ)
    (hX : Tendsto X atTop atTop)
    (hC : (fun t => (C t:ℝ)) =o[atTop] X) (hE : E =o[atTop] X)
    (herr : ∀ᶠ t in atTop,∀ g,
      |(S t g:ℝ)-(∑ j,if depthName index k d j=g then (1:ℝ) else 0)*X t|≤epsilon m*X t+E t) :
    ∀ᶠ t in atTop,∃ H : ℕ,∃ p : Fin (h+1) → ℕ,∃ delta : Fin m → ℤ,
      Nonempty (CorrectedComparableBaseline (depthName index k d) H p (S t) delta) ∧
      (∀ j,p j≤1) ∧ (∀ i,order t i%2=p (d (seedPiece central k hk i))%2) ∧
      100*((((h+1:ℕ):ℝ))+1)^2*((C t:ℝ)+1)+200*((m:ℝ)+1)^2*
        (∑ g,|(delta g:ℝ)|)≤(H/(h+1):ℕ) :=
  eventually_marked_corrected (depthName index k d) (fun i => d (seedPiece central k hk i))
    (depth_marks_injective central k hk d) order S X C E (Nat.succ_pos _)
    (depth_free_coordinates index central k hk d) hX hC hE herr

end ExactPath.FourLeafPattern
