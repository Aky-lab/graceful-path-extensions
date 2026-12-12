import ExactPath.ValleyActualArmApproximation
import ExactPath.ValleyActualNoArmBalance
import ExactPath.ValleyActualQuotientGuards

/-! Actual source large-scale valley theorem, with graph geometry, ordering,
rounding errors, parity and balance all derived from the source data. -/
namespace ExactPath.ValleyPattern
open WeightedSpine PacketContraction
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

/-- Every sufficiently large simultaneous even approximation of the fixed
positive actual edge weights has a midpoint-alpha count quotient. The only
source hypotheses are the actual spine, leaf/subcubic conditions, the valley
of actual side weights in source order, and local actual-edge guards. -/
theorem eventual_actual_valley_quotient
    (weight : Sym2 V → ℝ) (hp : ∀ e∈G.edgeSet,0<weight e)
    (hv : RealValleyList ((orderedSourceArms G P hT hlen hl hr hdeg).map
      (fun a => weight s(a.val,P.attachment G a))))
    (hg : P.Guards G weight) :
    ∃ N : ℕ, ∀ D≥N, ∀ (k : {v : V // v≠actualRoot G P hT} → ℕ),
      (∀ e,2≤k e) → (∀ e,k e%2=0) →
      (∀ e, |(D:ℝ)*weight ((actualEncoding G P hT).edge e).val-k e|≤1) →
      ∃ n, ∃ F : AlphaLabeling
        ((DecoratedContraction.layout (actualEncoding G P hT) (fun _=>0)
          (central G P hT hlen) (central_parent G P hT hlen)).quotient k) n,
        2*F.cut=n+1 ∧ F.cut=(n+1)/2 := by
  by_cases hne : Nonempty P.Off
  · let arms := orderedSourceArms G P hT hlen hl hr hdeg
    have hn := orderedSourceArms_ne_nil G P hT hlen hl hr hdeg hne
    obtain ⟨N,hN⟩ := real_valley_eventual_arm_list
      (actualRealArmHalves G P hT hlen hl hr hdeg weight)
      (actualRealArmHalves_nonempty G P hT hlen hl hr hdeg weight hne)
      (actualRealArmHalves_valley G P hT hlen hl hr hdeg weight hv)
      (actualRealArmHalves_positive G P hT hlen hl hr hdeg weight hp) 3 1
    refine ⟨N,?_⟩
    intro D hD k hk heven ha
    let L := spineLength G P hT (quotientLengths G P hT hlen k)
    let S := armLength G P hT (quotientLengths G P hT hlen k)
    let hL : ∀ i,0<L i := fun _ => quotientEdgeLengths_positive _ k hk _
    let hS : ∀ a,0<S a := fun _ => quotientEdgeLengths_positive _ k hk _
    let T := quotientTrunkLengths G P hT hlen hl hr hdeg k hk hne
    have herr := quotientTrunk_half_approximation G P hT hlen hl hr hdeg weight hp D k hk hne heven ha
    have hguards := sourceTrunkLengths_half_guards G P hT hlen hl hr hdeg L hL S hS hne 3
      (approximated_coordinate_guards G P hT hlen hl hr weight hg D k ha)
    have hpar := quotientTrunkLengths_parity G P hT hlen hl hr hdeg k hk hne heven
    have hw : T.firstSide/2::T.steps.map (fun s=>s.sideLength/2)=
        arms.map (fun a=>S a/2) :=
      sourceTrunkLengths_halfWidths G P hT hlen hl hr hdeg L hL S hS hne
    have hnm : arms.map (fun a=>S a/2) ≠ [] := by
      intro h
      exact hn (List.map_eq_nil_iff.mp h)
    have hlast : (T.firstSide/2::T.steps.map (fun s=>s.sideLength/2)).getLast (by simp)=
        S (arms.getLast hn)/2 :=
      (List.getLast_congr (by simp) hnm hw).trans (List.getLast_map hnm)
    have hright : (T.firstSide/2::T.steps.map (fun s=>s.sideLength/2)).getLast (by simp)≤
        (T.right+1)/2+3 := by
      rw [hlast]
      exact hguards.2.2
    obtain ⟨n,F,hmid⟩ := hN D hD T.firstSide T.left T.right T.leftPositive T.rightPositive T.steps
      (by simpa only [Nat.cast_one] using herr) hguards.1 hguards.2.1 hright hpar.2.1 hpar.1 hpar.2.2.1 hpar.2.2.2
    exact ⟨n,F.pullback (quotientTrunkIso G P hT hlen hl hr hdeg k hk hne),hmid⟩
  · letI : IsEmpty P.Off := not_nonempty_iff.mp hne
    exact ⟨0,fun _ _ k hk heven _ => quotient_no_arms_balanced_alpha G P hT hlen k hk heven⟩

end ExactPath.ValleyPattern
