import ExactPath.TreeBranchPatternSubdivisionDegree

/-! # Actual degree-five source junctions give graceful packet quotients -/
noncomputable section
namespace ExactPath.PacketContraction
attribute [local instance] Classical.propDecidable
open TreeBranchPattern

 theorem treeQuotient_five_graceful {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (hL : Nat.card (Leaves G)≤5) (hr : G.degree r=5)
    (k : {v : V // v≠r} → ℕ) (hk : ∀ e,6≤k e) (heven : ∀ e,k e%2=0) :
    ∃ t, Nonempty (GracefulLabeling (treeQuotient G r s hG hrs k) t) := by
  classical
  let R := treeEncoding G r hG
  let c : {v : V // v≠r} := ⟨s,hrs.ne.symm⟩
  let L := quotientEdgeLengths c k
  have hkp : ∀ e,2≤k e := fun e=>by have := hk e; omega
  let D := OrderedBranchPacketData.ofRooted R L (quotientEdgeLengths_positive c k hkp)
  let E : treeQuotient G r s hG hrs k ≃g D.graph :=
    rootedQuotientSubdivisionIso R (fun _=>1) (fun _=>Nat.zero_lt_one) c
      (rooted_central_parent R hrs _ _) k hkp
  let z := E.symm none
  have hz : (treeQuotient G r s hG hrs k).degree z=5 := by
    have hi := SimpleGraph.Iso.degree_eq E z
    have he : E z=none := E.apply_symm_apply none
    rw [he] at hi
    have hroot := orderedBranchSubdivision_root_degree R L
      (quotientEdgeLengths_positive c k hkp)
    exact hi.symm.trans (hroot.trans hr)
  letI : Nontrivial (Σ e,Fin (k e)) := by
    apply nontrivial_of_ne (⟨c,⟨0,by have := hk c; omega⟩⟩ : Σ e,Fin (k e))
      ⟨c,⟨1,by have := hk c; omega⟩⟩
    intro hh
    have := congrArg (fun v : Σ e,Fin (k e)=>v.2.val) hh
    simp at this
  have hQ := treeQuotient_isTree G r s hG hrs k (fun e=>by have := hk e; omega)
  have hcard : Nat.card (Leaves (treeQuotient G r s hG hrs k))≤5 :=
    (treeQuotient_card_leaves G r s hG hrs k hkp).le.trans hL
  have hd : ∀ v,v≠z → (treeQuotient G r s hG hrs k).degree v≤2 := by
    intro v hv
    by_contra hn
    have hb : 2≤(treeQuotient G r s hG hrs k).degree v := by omega
    have hp := pair_degree_le_card_leaves_add_two (treeQuotient G r s hG hrs k)
      hQ z v hv.symm (by omega) hb
    omega
  letI : Fintype (treeSkeleton G r s hG hrs).Group :=
    inferInstanceAs (Fintype {v : V // v≠r})
  exact (treeSkeleton G r s hG hrs).five_junction_graceful k hk heven hQ z hz hd

end ExactPath.PacketContraction
