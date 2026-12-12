import ExactPath.ValleyPatternBoundedBranch
import ExactPath.ValleyPatternWholeHost

/-! # Eventual alpha labeling for actual valley-spine designated patterns -/
namespace ExactPath.ValleyPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption
open scoped BigOperators

/-- For any finite tree and actual designated-edge quotient with a supplied
leaf-to-leaf subcubic caterpillar spine, only finitely many subdivision vectors
satisfying the exact valley order and incident-spine length guards fail alpha.
No labeling, representation, contraction, or asymptotic provider is assumed. -/
theorem valleyExceptions_finite {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S) :
    (valleyExceptions G S hG P).Finite := by
  classical
  suffices hall : ∀ n : ℕ,∀ (W : Type) [Finite W] (H : SimpleGraph W)
      (T : Set H.edgeSet) (hH : H.IsTree) (Q : HostPattern H T),
      Nat.card T=n → (valleyExceptions H T hH Q).Finite from
    hall (Nat.card S) V G S hG P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H T hH Q hcard
    letI : Fintype W := Fintype.ofFinite _
    letI : Fintype H.edgeSet := Fintype.ofFinite _
    have hsmall : ∀ (X : Type) [Finite X] (A : SimpleGraph X) (U : Set A.edgeSet)
        (hA : A.IsTree) (R : HostPattern A U), Nat.card U<Nat.card T →
        (valleyExceptions A U hA R).Finite := by
      intro X _ A U hA R hU
      exact ih (Nat.card U) (by omega) X A U hA R rfl
    by_contra hfinite
    obtain ⟨D⟩ := exists_splitBad H T hH Q hfinite
    have hfixed := D.fixedSites_empty_of_induction H T hH Q hsmall
    exact normalizedBad_impossible H T hH Q (D.normalized hfixed)
      (D.normalized_admissible hfixed) hsmall

/-- A single threshold on total inserted vertices suffices throughout the
constrained region, including sequences with some bounded designated lengths. -/
theorem total_length_threshold {V : Type} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S) :
    ∃ N : ℕ,∀ k : G.edgeSet → ℕ,(∀ e,e∉S → k e=0) →
      CountsAdmissible G S hG P k → N≤∑ e,k e →
      Alpha (graph G (canonicalOrientation G) k) := by
  classical
  let hf := valleyExceptions_finite G S hG P
  let f := hf.toFinset
  refine ⟨f.sup (fun k => ∑ e,k e)+1,?_⟩
  intro k hs ha ht
  by_contra hn
  have hk : k∈f := hf.mem_toFinset.mpr ⟨⟨hs,hn⟩,ha⟩
  have hb : (∑ e,k e)≤f.sup (fun k => ∑ e,k e) := Finset.le_sup hk
  omega

/-- The exact positive replacement-length region on the original host. -/
noncomputable def positiveLengthExceptions {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S) : Set (G.edgeSet → ℕ) :=
  {L | (∀ e,0<L e) ∧ (∀ e,e∉S → L e=1) ∧
    CountsAdmissible G S hG P (fun e => L e-1) ∧ ¬Alpha (full G L)}

 theorem positive_lengths_finite_exceptions {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S) :
    (positiveLengthExceptions G S hG P).Finite := by
  apply Set.Finite.of_injOn (f:=fun L e => L e-1) _ _ (valleyExceptions_finite G S hG P)
  · intro L hL
    exact ⟨⟨fun e he => by change L e-1=0; rw [hL.2.1 e he],hL.2.2.2⟩,hL.2.2.1⟩
  · intro L hL M hM heq
    funext e
    have he := congrFun heq e
    dsimp only at he
    have := hL.1 e
    have := hM.1 e
    omega

 theorem positive_lengths_threshold {V : Type} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S) :
    ∃ N : ℕ,∀ L : G.edgeSet → ℕ,(∀ e,0<L e) → (∀ e,e∉S → L e=1) →
      CountsAdmissible G S hG P (fun e => L e-1) →
      N≤∑ e,(L e-1) → Alpha (full G L) := by
  obtain ⟨N,hN⟩ := total_length_threshold G S hG P
  refine ⟨N,fun L _ hs ha ht => hN (fun e => L e-1) (fun e he => ?_) ha ht⟩
  change L e-1=0
  rw [hs e he]

end ExactPath.ValleyPattern
