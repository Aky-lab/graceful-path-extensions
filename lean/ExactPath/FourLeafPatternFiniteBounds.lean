import ExactPath.ComponentAbsorptionExceptions
import ExactPath.ComponentSubdivisionIdentity

/-! # Literal positive-length consequences of finite subdivision exceptions -/
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentAbsorption
open scoped BigOperators
universe u
variable {V : Type u} (G : SimpleGraph V) (S : Set G.edgeSet)

/-- Positive actual edge lengths, with every unselected edge retained as one
edge. The source graph is the literal full subdivision. -/
def positiveLengthExceptions : Set (G.edgeSet → ℕ) :=
  {L | (∀ e,0<L e) ∧ (∀ e,e∉S → L e=1) ∧ ¬Alpha (full G L)}

theorem positiveLengthExceptions_finite
    (hfinite : (alphaExceptions G (canonicalOrientation G) S).Finite) :
    (positiveLengthExceptions G S).Finite := by
  apply Set.Finite.of_injOn (f:=fun L e => L e-1) _ _ hfinite
  · intro L hL
    refine ⟨fun e he => by change L e-1=0; rw [hL.2.1 e he],hL.2.2⟩
  · intro L hL M hM heq
    funext e
    have he := congrFun heq e
    dsimp only at he
    have := hL.1 e
    have := hM.1 e
    omega

variable [Fintype G.edgeSet]

/-- A finite exception set gives one total-length threshold, with no
comparability or lower bound on each individual designated coordinate. -/
theorem total_threshold_of_finite_exceptions
    (hfinite : (alphaExceptions G (canonicalOrientation G) S).Finite) :
    ∃ N : ℕ,∀ k : G.edgeSet → ℕ,(∀ e,e∉S → k e=0) →
      N≤∑ e,k e → Alpha (graph G (canonicalOrientation G) k) := by
  classical
  let f := hfinite.toFinset
  refine ⟨f.sup (fun k => ∑ e,k e)+1,?_⟩
  intro k hs ht
  by_contra hn
  have hk : k∈f := hfinite.mem_toFinset.mpr ⟨hs,hn⟩
  have hb : (∑ e,k e)≤f.sup (fun k => ∑ e,k e) := Finset.le_sup hk
  omega

/-- The same threshold on the numbers of inserted vertices in the original
positive-length full subdivision, retaining all old vertex names. -/
theorem positive_length_threshold_of_finite_exceptions
    (hfinite : (alphaExceptions G (canonicalOrientation G) S).Finite) :
    ∃ N : ℕ,∀ L : G.edgeSet → ℕ,(∀ e,0<L e) → (∀ e,e∉S → L e=1) →
      N≤∑ e,(L e-1) → Alpha (full G L) := by
  obtain ⟨N,hN⟩ := total_threshold_of_finite_exceptions G S hfinite
  refine ⟨N,fun L _ hs ht => hN (fun e => L e-1) (fun e he => ?_) ht⟩
  change L e-1=0
  rw [hs e he]

end ExactPath.FourLeafPattern
