import ExactPath.TreeBranchPatternBalancedQuotient
import ExactPath.TreeBranchPatternSortedSpider

/-! # Five-junction graceful quotients with parity and sorting discharged -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The actual degree-five one-junction case needs no prescribed parity tuple
or sortedness: both are derived and transported to the original graph. -/
theorem five_junction_graceful (hG : G.IsTree) (P : ValleyPerfectPairing G)
    (hsep : LeafJunctionSeparated G 3) (c : V) (hc : G.degree c=5)
    (hd : ∀ v, v≠c → G.degree v≤2) :
    ∃ t, Nonempty (GracefulLabeling G t) := by
  classical
  obtain ⟨n,hn,C,hC⟩ := exists_canonical_single_junction_hub_iso G c hG hd 4 hc
  let E : starPathGraph n ≃g G := (starCanonicalIso n hn).trans C
  have hE : E none=c := by simp only [E,RelIso.trans_apply,starCanonicalIso_hub,hC]
  have hbranch : 3≤(starPathGraph n).degree none := by
    have hh := SimpleGraph.Iso.degree_eq E none
    rw [hE,hc] at hh
    omega
  have hmin : ∀ i,3≤n i := star_arm_length_bound n hn (hsep.pullback E) hbranch
  obtain ⟨t,⟨F⟩⟩ := matched_five_spider_graceful n hmin (pairingPullback P E)
  exact ⟨t,⟨F.pullback E.symm⟩⟩

end ExactPath.TreeBranchPattern

namespace ExactPath.PacketContraction.Skeleton
attribute [local instance] Classical.propDecidable

 theorem five_junction_graceful (S : Skeleton) [Fintype S.Group]
    (k : S.Group → ℕ) (hk : ∀ e,6≤k e) (heven : ∀ e,k e%2=0)
    (hQ : (S.quotient k).IsTree) (c : Σ e,Fin (k e))
    (hc : (S.quotient k).degree c=5)
    (hd : ∀ v, v≠c → (S.quotient k).degree v≤2) :
    ∃ t, Nonempty (GracefulLabeling (S.quotient k) t) := by
  classical
  have hsep : TreeBranchPattern.LeafJunctionSeparated (S.quotient k) 3 := by
    intro a b p ha hb
    have hh : 5≤p.length := S.leaf_junction_walk_length_ge_five k hk p ha hb
    exact (by decide : 3≤5).trans hh
  exact TreeBranchPattern.five_junction_graceful (S.quotient k) hQ
    (S.perfectPairing k heven) hsep c hc hd

end ExactPath.PacketContraction.Skeleton
