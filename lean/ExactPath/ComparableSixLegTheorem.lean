import ExactPath.ComparableSixLegNeighborhood
import ExactPath.ComparableContractionAllocation
import ExactPath.GeneralPacketComparableLift

namespace ExactPath.ComparableSixLeg
open scoped BigOperators
open PacketContraction QuotientPacket ComparableContraction

/-- Every positive order vector describes the literal six-leg tree, with its
central arm containing the hub and the other arms excluding it. -/
theorem tree (S : Fin 6 → ℕ) (hp : ∀ i,0<S i) : (skeleton.graph S).IsTree := by
  letI : Fintype skeleton.Group := inferInstanceAs (Fintype (Fin 6))
  apply Skeleton.graph_isTree skeleton S hp (0:Fin 6)
    (by intro i; simp [skeleton]) (fun i => i.val)
  intro e f b hh
  change (if e=0 then none else some (0,false))=some (f,b) at hh
  by_cases he : e=0
  · simp [he] at hh
  · simp only [he,if_false,Option.some.injEq,Prod.mk.injEq] at hh
    have hf := hh.1.symm
    subst f
    have hv : e.val≠0 := by intro h; apply he; exact Fin.ext h
    change 0<e.val
    omega

 theorem skeleton_asymmetric : skeleton.ParentAsymmetric := by
  unfold Skeleton.ParentAsymmetric skeleton
  decide

/-- Unconditional open six-leg family from the explicit 16-vertex contraction.
The conclusion concerns the exact requested leg orders, with no spare leaves. -/
theorem neighborhood_graceful (S : Fin 6 → ℕ) (X : ℝ) (hX : 10000000≤X)
    (herr : ∀ j,|(S j:ℝ)-(counts j:ℝ)*X|≤X/1000000) :
    (skeleton.graph S).IsTree ∧ Graceful (skeleton.graph S) := by
  classical
  letI : Fintype skeleton.Group := inferInstanceAs (Fintype (Fin 6))
  have hcp : ∀ i,0<counts i := by decide
  have hSp : ∀ i,0<S i := by
    intro i
    have hi := (abs_le.mp (herr i)).1
    have hc : (1:ℝ)≤counts i := by exact_mod_cast hcp i
    have hx : 0≤X := by linarith
    have hh := mul_le_mul_of_nonneg_right hc hx
    have hpos : (0:ℝ)<S i := by nlinarith
    exact_mod_cast hpos
  refine ⟨tree S hSp,?_⟩
  let g := labeling
  let dpt := depth g
  let name := depthName (Equiv.refl (Fin 6)) counts dpt
  have hn : ∀ j,(∑ i,if name i=j then (1:ℕ) else 0)=counts j := by
    exact depth_name_counts (Equiv.refl (Fin 6)) counts dpt
  obtain ⟨p,hp,hreserve,⟨C⟩⟩ := neighborhood_corrected_allocation name hn S X hX herr
  have hQ : graph.IsTree := tree counts hcp
  have hdeg : ∀ v,graph.degree v≤2*6 := by
    intro v
    have hh := skeleton.degree_le_twice_groups counts v
    rw [← SimpleGraph.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at hh ⊢
    norm_num only [skeleton,Fintype.card_fin] at hh
    exact hh
  let w : ∀ e : Fin 6,Fin (counts e)→ℕ := fun e j =>
    C.lower (dpt ⟨e,j⟩)+C.upper (dpt ⟨e,j⟩)
  have hw : ∀ e j,0<w e j := by
    intro e j
    have := C.size_ge_two (dpt ⟨e,j⟩)
    dsimp [w]
    omega
  have ht : ∀ e,∑ j,w e j=S e := by
    exact (corrected_piece_totals (Equiv.refl (Fin 6)) counts dpt _ p S _ C).2
  have hpacket := corrected_comparable_path_lift g hQ C hp hdeg hreserve
    (skeleton.boolPorts counts)
  have iso := skeleton.flattenIso counts w hw
  rw [skeleton.pieces_eq_boolPacketGraph counts w skeleton_asymmetric hw] at iso
  have hflat := (graceful_iso_iff iso).mp hpacket
  have he : (fun e => ∑ j,w e j)=S := funext ht
  change Graceful (skeleton.graph (fun e : Fin 6 => ∑ j,w e j)) at hflat
  exact (congrArg (fun n : Fin 6 → ℕ => Graceful (skeleton.graph n)) he).mp hflat

end ExactPath.ComparableSixLeg
