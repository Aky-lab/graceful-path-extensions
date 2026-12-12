import ExactPath.TreeBranchPatternSixCanonical
import ExactPath.TreeBranchPatternQuotientLeaves
import ExactPath.TreeBranchPatternCentralChoice

/-! # Literal original star trees and their distinguished packet arm -/
noncomputable section
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
open OrderedBranchPacketData PacketContraction
variable {V : Type} {G : SimpleGraph V} {r : V}

/-- A source root adjacent to every other vertex has no deeper parent groups. -/
theorem rooted_star_parent_none (R : RootedEdgeEncoding G r)
    (hstar : ∀ v,v≠r → G.Adj r v) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) (e : {v : V // v≠r}) :
    (ofRooted R length positive).parent e=none := by
  apply (rooted_parent_none_iff R length positive e).mpr
  rcases (R.adj_iff r e.val).mp (hstar e.val e.property) with h|h
  · exact (h.1 rfl).elim
  · exact h.2

/-- The physical rooted subdivision of an actual star is literally its star
path graph, retaining every edge name and every internal path coordinate. -/
def rootedStarIso (R : RootedEdgeEncoding G r)
    (hstar : ∀ v,v≠r → G.Adj r v) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) :
    starPathGraph length ≃g (ofRooted R length positive).graph where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro (_ | ⟨e,i⟩) (_ | ⟨f,j⟩)
    · rfl
    · change ((ofRooted R length positive).parent f=none ∧ j.val=0) ↔ j.val=0
      simp [rooted_star_parent_none R hstar length positive f]
    · change ((ofRooted R length positive).parent e=none ∧ i.val=0) ↔ i.val=0
      simp [rooted_star_parent_none R hstar length positive e]
    · change ((e=f ∧ (i.val+1=j.val ∨ j.val+1=i.val)) ∨
        ((ofRooted R length positive).parent f=some e ∧ _ ∧ _) ∨
        ((ofRooted R length positive).parent e=some f ∧ _ ∧ _)) ↔ _
      rw [rooted_star_parent_none R hstar length positive f,rooted_star_parent_none R hstar length positive e]
      simp only [reduceCtorEq,false_and,or_false]
      constructor
      · rintro ⟨rfl,h⟩
        exact ⟨rfl,by simpa only [SimpleGraph.pathGraph_adj] using h⟩
      · rintro ⟨h,hij⟩
        change e=f at h
        subst f
        exact ⟨rfl,by simpa only [SimpleGraph.pathGraph_adj] using hij⟩

/-- The source star's literal nonroot vertices are its actual root neighbors. -/
def starNeighborEquiv (hstar : ∀ v,v≠r → G.Adj r v) :
    {v : V // v≠r} ≃ G.neighborSet r where
  toFun e := ⟨e.val,hstar e.val e.property⟩
  invFun e := ⟨e.val,e.property.ne.symm⟩
  left_inv := by intro e; rfl
  right_inv := by intro e; rfl

 theorem star_card_nonroot [Fintype V] [DecidableRel G.Adj]
    (hstar : ∀ v,v≠r → G.Adj r v) : Fintype.card {v : V // v≠r}=G.degree r := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (starNeighborEquiv hstar)

/-- The central edge is put at index zero without changing its original name. -/
def starSixGroupEquiv [Fintype V] [DecidableRel G.Adj]
    (hstar : ∀ v,v≠r → G.Adj r v) (hr : G.degree r=6) (c : {v : V // v≠r}) :
    Fin 6 ≃ {v : V // v≠r} :=
  let e := Fintype.equivFinOfCardEq ((star_card_nonroot hstar).trans hr)
  (Equiv.swap 0 (e c)).trans e.symm

@[simp] theorem starSixGroupEquiv_zero [Fintype V] [DecidableRel G.Adj]
    (hstar : ∀ v,v≠r → G.Adj r v) (hr : G.degree r=6) (c : {v : V // v≠r}) :
    starSixGroupEquiv hstar hr c 0=c := by
  simp [starSixGroupEquiv]

end ExactPath.TreeBranchPattern

namespace ExactPath.PacketContraction
attribute [local instance] Classical.propDecidable
open TreeBranchPattern OrderedBranchPacketData

/-- Selecting a shortest packet on an actual six-arm source star produces the
canonical odd central arm and five even outer arms, with an actual labeling. -/
theorem treeQuotient_six_star_graceful {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (hstar : ∀ v,v≠r → G.Adj r v) (hr : G.degree r=6)
    (k : {v : V // v≠r} → ℕ) (hk : ∀ e,6≤k e) (heven : ∀ e,k e%2=0)
    (hsmall : ∀ e,k ⟨s,hrs.ne.symm⟩≤k e) :
    ∃ t,Nonempty (GracefulLabeling (treeQuotient G r s hG hrs k) t) := by
  classical
  let R := treeEncoding G r hG
  let c : {v : V // v≠r} := ⟨s,hrs.ne.symm⟩
  let e := starSixGroupEquiv hstar hr c
  have he0 : e 0=c := starSixGroupEquiv_zero hstar hr c
  let L := quotientEdgeLengths c k
  have hkp : ∀ i,2≤k i := fun i=>by have := hk i; omega
  let hL := quotientEdgeLengths_positive c k hkp
  let n := L ∘ e
  have hn : ∀ i,0<n i := fun i=>hL (e i)
  let A : treeQuotient G r s hG hrs k ≃g (ofRooted R L hL).graph :=
    rootedQuotientSubdivisionIso R (fun _=>1) (fun _=>Nat.zero_lt_one) c
      (rooted_central_parent R hrs _ _) k hkp
  let B := rootedStarIso R hstar L hL
  let C := starPathReindexIso L e
  let D := starCanonicalIso n hn
  have hncount : ∀ i,canonicalArmOrders n i=k (e i) := by
    intro i
    induction i using Fin.cases with
    | zero =>
      change L (e 0)+1=k (e 0)
      rw [he0]
      dsimp [L,quotientEdgeLengths]
      simp only [if_true]
      have := hk c
      omega
    | succ i =>
      have hne : e i.succ≠c := by
        intro he
        have hh := e.injective (he.trans he0.symm)
        exact Fin.succ_ne_zero i hh
      change L (e i.succ)=k (e i.succ)
      simp [L,quotientEdgeLengths,hne]
  let T := SpiderCanonical.castIso (canonicalArmOrders n) (k ∘ e)
    (canonicalArmOrders_pos n hn) (fun i=>by change 0<k (e i); have := hk (e i); omega) hncount
  obtain ⟨t,⟨F⟩⟩ := six_even_packets_graceful (k ∘ e) (fun i=>hk (e i))
    (fun i=>heven (e i)) (fun i=>by simpa only [Function.comp_apply,he0] using hsmall (e i))
  exact ⟨t,⟨F.pullback (A.trans (B.symm.trans (C.symm.trans (D.trans T))))⟩⟩

end ExactPath.PacketContraction
