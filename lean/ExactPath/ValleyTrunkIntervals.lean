import ExactPath.ValleyTrunkMeasures

namespace ExactPath.ValleyPattern
universe u

/-- Every target link joins consecutive actual entries; its side fiber is the
next actual arm and its length is the exact coordinate difference. -/
theorem orderedTrunkSteps_links {A : Type u} (site side : A → ℕ)
    (first : A) (arms : List A)
    (horder : (first::arms).Pairwise (fun a b => site a < site b))
    (hside : ∀ a ∈ arms, 0 < side a) :
    ∀ s ∈ orderedTrunkSteps site side (site first) arms
      (List.pairwise_cons.mp horder).1 (List.pairwise_cons.mp horder).2 hside,
      ∃ a b, (a,b) ∈ (first::arms).zip arms ∧ site a < site b ∧
        s.trunkLength=site b-site a ∧ s.sideLength=side b := by
  induction arms generalizing first with
  | nil => simp [orderedTrunkSteps]
  | cons a as ih =>
    intro s hs
    simp only [orderedTrunkSteps,List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨first,a,by simp,(List.pairwise_cons.mp horder).1 a (by simp),rfl,rfl⟩
    · obtain ⟨b,c,hbc,hlt,hlen,hside'⟩ := ih a (List.pairwise_cons.mp horder).2
        (fun b hb => hside b (List.mem_cons_of_mem a hb)) s hs
      exact ⟨b,c,List.mem_cons_of_mem _ hbc,hlt,hlen,hside'⟩

attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

/-- Target interjunction edges are exactly the summed original physical
spine edges between consecutive actual arms. -/
theorem sourceTrunkLengths_links (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off) :
    let D := sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne
    let arms := orderedSourceArms G P hT hlen hl hr hdeg
    ∀ s ∈ D.steps, ∃ a b : P.Off,
      (a,b) ∈ arms.zip arms.tail ∧
      P.attachmentIndex G hT a < P.attachmentIndex G hT b ∧
      s.trunkLength=intervalLength length (P.attachmentIndex G hT a).val
        (P.attachmentIndex G hT b).val ∧ s.sideLength=side b := by
  unfold sourceTrunkLengths
  dsimp only [orderedTrunkLengths]
  intro s hs'
  obtain ⟨a,b,hab,hlt,hslen,hside⟩ := orderedTrunkSteps_links
    (physicalArmSite G P hT length) side _ _
      (by rw [List.cons_head_tail]; exact orderedSourceArms_physical_pairwise G P hT hlen hl hr hdeg length hp)
      (fun a _ => hs a) s hs'
  have hi : P.attachmentIndex G hT a < P.attachmentIndex G hT b := by
    by_contra hn
    have hm := (intervalLength_strictMono length hp).monotone (le_of_not_gt hn)
    change physicalArmSite G P hT length b ≤ physicalArmSite G P hT length a at hm
    omega
  refine ⟨a,b,?_,hi,?_,hside⟩
  · simpa only [List.cons_head_tail] using hab
  · rw [hslen]
    exact physicalArmSite_difference G P hT length a b hi.le

end ExactPath.ValleyPattern
