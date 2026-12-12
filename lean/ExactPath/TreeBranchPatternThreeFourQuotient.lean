import ExactPath.TreeBranchPatternGroupTransport
import ExactPath.TreeBranchPatternTwoArmPath
import ExactPath.TreeBranchPatternQuotientLeaves
import ExactPath.ThreeFourPacketModel

/-! # Actual central-edge choice for the degree-three/four quotient -/
noncomputable section
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
open OrderedBranchPacketData PacketContraction
variable {V : Type} {G : SimpleGraph V} {a b : V}

/-- The chosen central source edge puts the two and three outer arms on their
correct endpoint, preserving every actual source vertex name. -/
theorem threeFourGroupEquiv_parent [Fintype V] [DecidableRel G.Adj]
    (R : RootedEdgeEncoding G a) (hab : G.Adj a b)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) (ha : G.degree a=3) (hb : G.degree b=4)
    (length : {v : V // v≠a} → ℕ) (positive : ∀ e,0<length e) :
    ∀ i,(centralSkeleton (ofRooted R length positive) ⟨b,hab.ne.symm⟩
      (rooted_central_parent R hab length positive)).parent (threeFourGroupEquiv R hab hleaf ha hb i) =
      (ThreeFourPacketModel.skeleton.parent i).map
        (fun p=>(threeFourGroupEquiv R hab hleaf ha hb p.1,p.2)) := by
  rintro (_ | (i | i))
  · simp [centralSkeleton,ThreeFourPacketModel.skeleton] <;> rfl
  · let x : LeftOuter R hab := (Fintype.equivFinOfCardEq (leftOuter_card R hab ha)).symm i
    have hx : threeFourGroupEquiv R hab hleaf ha hb (some (Sum.inl i))=x.val := rfl
    have hp := (rooted_parent_none_iff R length positive x.val).mpr x.property.2
    rw [hx]
    simp only [centralSkeleton,ThreeFourPacketModel.skeleton,Option.map,threeFourGroupEquiv_none]
    split_ifs with he
    · exact (x.property.1 he).elim
    · rw [hp]
      rfl
  · let x : RightOuter R hab := (Fintype.equivFinOfCardEq (rightOuter_card R hab hb)).symm i
    have hx : threeFourGroupEquiv R hab hleaf ha hb (some (Sum.inr i))=x.val := rfl
    have hp := (rooted_parent_some_iff R length positive x.val ⟨b,hab.ne.symm⟩).mpr x.property
    have hne : x.val≠⟨b,hab.ne.symm⟩ := by
      intro he
      have hh := x.property
      rw [he] at hh
      change R.parent b=b at hh
      rw [rooted_parent_of_adj R hab] at hh
      exact hab.ne hh
    rw [hx]
    simp only [centralSkeleton,ThreeFourPacketModel.skeleton,Option.map,threeFourGroupEquiv_none]
    split_ifs with he
    · exact (hne he).elim
    · rw [hp]
      rfl

/-- The actual central-edge quotient is the explicit six-group model. Its
five outer arm counts are exactly the original noncentral group counts. -/
def centralThreeFourModelIso [Fintype V] [DecidableRel G.Adj]
    (R : RootedEdgeEncoding G a) (hab : G.Adj a b)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) (ha : G.degree a=3) (hb : G.degree b=4)
    (length : {v : V // v≠a} → ℕ) (positive : ∀ e,0<length e)
    (k : {v : V // v≠a} → ℕ) :
    ThreeFourPacketModel.skeleton.graph (k ∘ threeFourGroupEquiv R hab hleaf ha hb) ≃g
      (centralSkeleton (ofRooted R length positive) ⟨b,hab.ne.symm⟩
        (rooted_central_parent R hab length positive)).graph k :=
  Skeleton.groupIso
    (centralSkeleton (ofRooted R length positive) ⟨b,hab.ne.symm⟩
      (rooted_central_parent R hab length positive))
    ThreeFourPacketModel.skeleton (threeFourGroupEquiv R hab hleaf ha hb)
    (threeFourGroupEquiv_parent R hab hleaf ha hb length positive) k

end ExactPath.TreeBranchPattern

namespace ExactPath.PacketContraction
attribute [local instance] Classical.propDecidable
open TreeBranchPattern

/-- Centralizing the actual degree-three/four junction edge makes all three
outer degree-four arms even. This parity is inherited from the actual groups,
not supplied as a hidden hypothesis on an arbitrary graph presentation. -/
theorem treeQuotient_three_four_graceful {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (hG : G.IsTree) (hab : G.Adj a b)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) (ha : G.degree a=3) (hb : G.degree b=4)
    (k : {v : V // v≠a} → ℕ) (hk : ∀ e,6≤k e) (heven : ∀ e,k e%2=0) :
    ∃ t, Nonempty (GracefulLabeling (treeQuotient G a b hG hab k) t) := by
  classical
  let R := treeEncoding G a hG
  let e := threeFourGroupEquiv R hab hleaf ha hb
  let q := k ∘ e
  let E := centralThreeFourModelIso R hab hleaf ha hb (fun _=>1) (fun _=>Nat.zero_lt_one) k
  have hq : ∀ i,6≤q i := fun i=>hk (e i)
  let M := ThreeFourPacketModel.graphIso q (by have := hq none; omega)
  let C := E.symm.trans M
  letI : Fintype (treeSkeleton G a b hG hab).Group :=
    inferInstanceAs (Fintype {v : V // v≠a})
  let P := (treeSkeleton G a b hG hab).perfectPairing k heven
  obtain ⟨t,⟨F⟩⟩ := matched_double_star_graceful
    (ThreeFourPacketModel.leftLengths q) (ThreeFourPacketModel.rightLengths q) (q none-2)
    (fun i=>by have := hq (some (Sum.inl i)); exact le_trans (by decide) this)
    (fun i=>by have := hq (some (Sum.inr i)); exact le_trans (by decide) this)
    (fun i=>heven (e (some (Sum.inr i)))) (pairingPullback P C.symm)
  exact ⟨t,⟨F.pullback C⟩⟩

end ExactPath.PacketContraction
