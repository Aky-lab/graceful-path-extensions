import ExactPath.ValleyPatternWeightedContraction
import ExactPath.ValleyLimits

/-! # Retention and local inequalities at both asymptotic scales -/
namespace ExactPath.ValleyPattern
open ComponentQuotient Filter
open scoped Topology
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G)

/-- Coordinate limits of actual locally guarded edge lengths remain guarded. -/
theorem guards_of_tendsto (length : ℕ → Sym2 V → ℝ) (limit : Sym2 V → ℝ)
    (hlim : ∀ e, Tendsto (fun n => length n e) atTop (nhds (limit e)))
    (hg : ∀ n, P.Guards G (length n)) : P.Guards G limit := by
  intro v y hy
  exact le_of_tendsto_of_tendsto' (hlim _) (hlim _) (fun n => hg n v y hy)

/-- Edges whose actual lengths diverge, used when absorbing bounded sites. -/
def divergingCut (length : ℕ → Sym2 V → ℝ) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ Tendsto (fun n => length n e) atTop atTop}

 theorem divergingCut_subset (length : ℕ → Sym2 V → ℝ) :
    divergingCut G length ⊆ G.edgeSet := fun _ h => h.1

/-- A diverging arm forces every incident guard to diverge. Thus bounded-site
absorption cannot remove a guard at any surviving side-arm junction. -/
theorem divergingCut_guards (length : ℕ → Sym2 V → ℝ) (hg : ∀ n, P.Guards G (length n))
    (v : P.Off) (hv : s(v.val,P.attachment G v) ∈ divergingCut G length)
    (y : V) (hy : G.Adj (P.attachment G v) y) :
    s(P.attachment G v,y) ∈ divergingCut G length :=
  ⟨hy,tendsto_atTop_mono (fun n => hg n v y hy) hv.2⟩

/-- Bounded-site absorption inherits the exact local inequalities at every
term of the original sequence, without changing surviving edge lengths. -/
theorem diverging_weighted_guards (hT : G.IsTree) (length : ℕ → Sym2 V → ℝ)
    (hg : ∀ n, P.Guards G (length n)) (n : ℕ) :
    (contractedSpine G P (divergingCut G length) hT (divergingCut_subset G length)).Guards
      (quotient G (divergingCut G length))
      (quotientRawWeight G (divergingCut G length) hT.isAcyclic
        (divergingCut_subset G length) (length n)) :=
  contracted_weighted_guards G P (divergingCut G length) hT (divergingCut_subset G length)
    (length n) (hg n) (divergingCut_guards G P length hg)

/-- Taking positive limits and then contracting inherits exact major-scale
local inequalities, with all attachment and weight transports already derived. -/
theorem limit_positive_weighted_guards (hT : G.IsTree)
    (length : ℕ → Sym2 V → ℝ) (limit : Sym2 V → ℝ)
    (hlim : ∀ e, Tendsto (fun n => length n e) atTop (nhds (limit e)))
    (hg : ∀ n, P.Guards G (length n)) :
    (contractedSpine G P (positiveCut G limit) hT (positiveCut_subset G limit)).Guards
      (quotient G (positiveCut G limit))
      (quotientRawWeight G (positiveCut G limit) hT.isAcyclic (positiveCut_subset G limit) limit) :=
  positive_weighted_guards G P hT limit (guards_of_tendsto G P length limit hlim hg)

end ExactPath.ValleyPattern
