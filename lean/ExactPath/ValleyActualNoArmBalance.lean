import ExactPath.ValleyTrunkQuotient
import ExactPath.ValleyQuotientBalance

namespace ExactPath.ValleyPattern
open WeightedSpine PacketContraction
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)

/-- The path case needs no large-scale valley argument. Its even number of
vertices has the explicit consecutive-vertex perfect matching. -/
theorem quotient_no_arms_balanced_alpha [IsEmpty P.Off]
    (k : {v : V // v≠actualRoot G P hT} → ℕ) (hk : ∀ e,2≤k e)
    (heven : ∀ e,k e%2=0) :
    ∃ n, ∃ F : AlphaLabeling
      ((DecoratedContraction.layout (actualEncoding G P hT) (fun _=>0)
        (central G P hT hlen) (central_parent G P hT hlen)).quotient k) n,
      2*F.cut=n+1 ∧ F.cut=(n+1)/2 := by
  let L := spineLength G P hT (quotientLengths G P hT hlen k)
  have hodd : (∑i,L i)%2=1 := by
    rw [← intervalLength_eq_sum]
    apply intervalLength_total_odd hlen
    · intro e he
      dsimp [L]
      rw [quotient_spine_length,if_neg (by omega)]
      exact heven _
    · dsimp [L]
      rw [quotient_spine_length,if_pos (by dsimp; omega)]
      have hh := hk (actualEdges G P hT (.inl ⟨P.walk.length-1,by omega⟩))
      have he := heven (actualEdges G P hT (.inl ⟨P.walk.length-1,by omega⟩))
      dsimp
      omega
  let m := (∑i,L i)+1
  have hm : m%2=0 := by dsimp [m]; omega
  have hp : 0<m := by dsimp [m]; omega
  have ha : AllowedPathEndpoint m 0 := by
    constructor
    · omega
    · right; omega
  obtain ⟨F,_,_,_⟩ := exists_alpha_labeling_path m 0 ha
  have hmid := (valleyEvenPathPairing_of_even m hm).alpha_midpoint F
  exact ⟨m-1,F.pullback (quotientNoArmsIso G P hT hlen k hk),hmid⟩

end ExactPath.ValleyPattern
