import ExactPath.TreeBranchPatternLongDoubleJunction
import ExactPath.TreeBranchPatternMatchedSpider
import ExactPath.PacketContractionLeafDistance

/-! # Balanced alpha labelings of actual small-leaf even-group quotients -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

 theorem single_junction_balanced_alpha (hG : G.IsTree)
    (P : ValleyPerfectPairing G) (hsep : LeafJunctionSeparated G 3)
    (c : V) (hd : ∀ v, v≠c → G.degree v≤2)
    (k : ℕ) (hk : k=2 ∨ k=3) (hc : G.degree c=k+1) :
    ∃ t, ∃ F : AlphaLabeling G t, 2*F.cut=t+1 := by
  classical
  obtain ⟨n,hn,C,hC⟩ := exists_canonical_single_junction_hub_iso G c hG hd k hc
  let E : starPathGraph n ≃g G := (starCanonicalIso n hn).trans C
  have hE : E none=c := by simp only [E,RelIso.trans_apply,starCanonicalIso_hub,hC]
  have hbranch : 3≤(starPathGraph n).degree none := by
    have hh := SimpleGraph.Iso.degree_eq E none
    rw [hE,hc] at hh
    rcases hk with rfl | rfl <;> omega
  have hmin : ∀ i,3≤n i := star_arm_length_bound n hn (hsep.pullback E) hbranch
  obtain ⟨t,F,hF⟩ := matched_spider_balanced_alpha hk n hmin (pairingPullback P E)
  exact ⟨t,F.pullback E.symm,hF⟩

/-- The small-leaf theorem for an actual finite tree: the matching and the
actual leaf-to-junction distance imply all needed canonical parity/length data. -/
theorem small_leaf_balanced_alpha (hG : G.IsTree)
    (hL : Nat.card (Leaves G)≤4) (P : ValleyPerfectPairing G)
    (hsep : LeafJunctionSeparated G 3) :
    ∃ t, ∃ F : AlphaLabeling G t, 2*F.cut=t+1 := by
  classical
  rcases four_leaf_path_or_junctions G hG hL with hp | ⟨c,hc,hd⟩ | ⟨a,b,hab,ha,hb,hd⟩
  · obtain ⟨n,hn,⟨E⟩⟩ := hp
    have he : AllowedPathEndpoint n 0 := by unfold AllowedPathEndpoint; omega
    obtain ⟨F,_⟩ := exists_alpha_labeling_path n 0 he
    let A := F.pullback E.symm
    exact ⟨n-1,A,(P.alpha_midpoint A).1⟩
  · rcases hc with hc | hc
    · exact single_junction_balanced_alpha G hG P hsep c hd 2 (Or.inl rfl) hc
    · exact single_junction_balanced_alpha G hG P hsep c hd 3 (Or.inr rfl) hc
  · obtain ⟨m,n,k,r,s,E,hl,hr,hl',hr'⟩ :=
      exists_long_double_junction_iso G hG hsep a b hab ha hb hd
    obtain ⟨t,F,hF⟩ := matched_connector_balanced_alpha m n k r s hl hr hl' hr' (pairingPullback P E)
    exact ⟨t,F.pullback E.symm,hF⟩

end ExactPath.TreeBranchPattern

namespace ExactPath.PacketContraction.Skeleton
attribute [local instance] Classical.propDecidable

/-- All-even group counts of at least six yield an actual midpoint alpha
labeling whenever the literal quotient is a tree with at most four leaves.
There is no supplied classification, arm parity, arm size, or alpha provider. -/
theorem small_leaf_balanced_alpha (S : Skeleton) [Fintype S.Group]
    (k : S.Group → ℕ) (hk : ∀ e,6≤k e) (heven : ∀ e,k e%2=0)
    (hQ : (S.quotient k).IsTree) (hL : Nat.card (TreeBranchPattern.Leaves (S.quotient k))≤4) :
    ∃ t, ∃ F : AlphaLabeling (S.quotient k) t, 2*F.cut=t+1 ∧ F.cut=(t+1)/2 := by
  classical
  have hsep : TreeBranchPattern.LeafJunctionSeparated (S.quotient k) 3 := by
    intro a b p ha hb
    have hh : 5≤p.length := S.leaf_junction_walk_length_ge_five k hk p ha hb
    exact (by decide : 3≤5).trans hh
  obtain ⟨t,F,hF⟩ := TreeBranchPattern.small_leaf_balanced_alpha (S.quotient k) hQ hL
    (S.perfectPairing k heven) hsep
  exact ⟨t,F,hF,by omega⟩

end ExactPath.PacketContraction.Skeleton
