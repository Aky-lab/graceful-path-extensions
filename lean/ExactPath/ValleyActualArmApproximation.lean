import ExactPath.ValleyActualQuotientNumerical
import ExactPath.ValleyActualEdgeWeights
import ExactPath.ValleyTrunkQuotient
import ExactPath.ValleyTrunkSlack

namespace ExactPath.ValleyPattern
open WeightedSpine PacketContraction
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

noncomputable def actualRealArmHalves (weight : Sym2 V → ℝ) : List ℝ :=
  (orderedSourceArms G P hT hlen hl hr hdeg).map
    (fun a => weight s(a.val,P.attachment G a)/2)

theorem actualRealArmHalves_nonempty (weight : Sym2 V → ℝ) (hne : Nonempty P.Off) :
    actualRealArmHalves G P hT hlen hl hr hdeg weight ≠ [] := by
  intro h
  exact orderedSourceArms_ne_nil G P hT hlen hl hr hdeg hne (List.map_eq_nil_iff.mp h)

theorem actualRealArmHalves_positive (weight : Sym2 V → ℝ)
    (hp : ∀ e∈G.edgeSet,0<weight e) :
    ∀ a∈actualRealArmHalves G P hT hlen hl hr hdeg weight,0<a := by
  intro a ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact div_pos (hp _ (P.attachment_adj G v)) (by norm_num)

theorem actualRealArmHalves_valley (weight : Sym2 V → ℝ)
    (hv : RealValleyList ((orderedSourceArms G P hT hlen hl hr hdeg).map
      (fun a => weight s(a.val,P.attachment G a)))) :
    RealValleyList (actualRealArmHalves G P hT hlen hl hr hdeg weight) := by
  simpa only [List.map_map,Function.comp_def,actualRealArmHalves] using hv.divide 2 (by norm_num)

/-- The same approximating incoming-edge counts supply all actual arm
half-width approximations in the original geometric order. -/
theorem quotientTrunk_half_approximation (weight : Sym2 V → ℝ)
    (hp : ∀ e∈G.edgeSet,0<weight e) (D : ℕ)
    (k : {v : V // v≠actualRoot G P hT} → ℕ) (hk : ∀ e,2≤k e)
    (hne : Nonempty P.Off) (heven : ∀ e,k e%2=0)
    (ha : ∀ e, |(D:ℝ)*weight ((actualEncoding G P hT).edge e).val-k e|≤1) :
    let T := quotientTrunkLengths G P hT hlen hl hr hdeg k hk hne
    List.Forall₂ (fun (a : ℝ) (j : ℕ) => 0≤a ∧ |(D:ℝ)*a-j|≤1)
      (actualRealArmHalves G P hT hlen hl hr hdeg weight)
      (T.firstSide/2::T.steps.map (fun s => s.sideLength/2)) := by
  have hw := sourceTrunkLengths_halfWidths G P hT hlen hl hr hdeg
    (spineLength G P hT (quotientLengths G P hT hlen k))
    (fun _ => quotientEdgeLengths_positive _ k hk _)
    (armLength G P hT (quotientLengths G P hT hlen k))
    (fun _ => quotientEdgeLengths_positive _ k hk _) hne
  change List.Forall₂ _ _ (_::_)
  unfold quotientTrunkLengths subdivisionTrunkLengths
  rw [hw]
  unfold actualRealArmHalves
  have hpoint : ∀ a : P.Off,
      0≤weight s(a.val,P.attachment G a)/2 ∧
      |(D:ℝ)*(weight s(a.val,P.attachment G a)/2)-
        (armLength G P hT (quotientLengths G P hT hlen k) a/2:ℕ)|≤1 := by
    intro a
    refine ⟨le_of_lt (div_pos (hp _ (P.attachment_adj G a)) (by norm_num)),?_⟩
    rw [quotient_arm_length]
    apply even_half_approximation D _ _ (heven _)
    simpa only [actualEdge_arm] using ha (actualEdges G P hT (.inr a))
  induction orderedSourceArms G P hT hlen hl hr hdeg with
  | nil => exact List.Forall₂.nil
  | cons a as ih => exact List.Forall₂.cons (hpoint a) ih

end ExactPath.ValleyPattern
