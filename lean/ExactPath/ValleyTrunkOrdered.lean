import ExactPath.ValleyTrunkIdentification

namespace ExactPath.ValleyPattern
universe u
variable {A : Type u}

/-- The final physical junction in an ordered list; the empty suffix retains
its actual preceding junction. -/
def lastArmSite (site : A → ℕ) : ℕ → List A → ℕ
  | previous,[] => previous
  | _,a::as => lastArmSite site (site a) as

/-- Consecutive differences of actual ordered positions, retaining the side
length at the next actual junction. -/
def orderedTrunkSteps (site side : A → ℕ) (previous : ℕ) (arms : List A)
    (hprev : ∀ a ∈ arms, previous < site a)
    (horder : arms.Pairwise (fun a b => site a < site b))
    (hside : ∀ a ∈ arms, 0 < side a) : List TrunkArmStep :=
  match arms with
  | [] => []
  | a::as =>
    { trunkLength := site a-previous
      trunkPositive := by have := hprev a (by simp); omega
      sideLength := side a
      sidePositive := hside a (by simp) } ::
    orderedTrunkSteps site side (site a) as
      (List.pairwise_cons.mp horder).1 (List.pairwise_cons.mp horder).2
      (fun b hb => hside b (List.mem_cons_of_mem a hb))

theorem orderedTrunkSteps_specs (site side : A → ℕ) (previous : ℕ) (arms : List A)
    (hprev : ∀ a ∈ arms, previous < site a)
    (horder : arms.Pairwise (fun a b => site a < site b))
    (hside : ∀ a ∈ arms, 0 < side a) :
    trunkSpecs previous (orderedTrunkSteps site side previous arms hprev horder hside) =
      arms.map (fun a => (site a,side a)) := by
  induction arms generalizing previous with
  | nil => rfl
  | cons a as ih =>
    have ha := hprev a (by simp)
    have he : previous+(site a-previous)=site a := by omega
    simp only [orderedTrunkSteps,trunkSpecs,he,List.map_cons]
    rw [ih]

theorem orderedTrunkSteps_total (site side : A → ℕ) (previous : ℕ) (arms : List A)
    (hprev : ∀ a ∈ arms, previous < site a)
    (horder : arms.Pairwise (fun a b => site a < site b))
    (hside : ∀ a ∈ arms, 0 < side a) :
    previous+((orderedTrunkSteps site side previous arms hprev horder hside).map
      TrunkArmStep.trunkLength).sum = lastArmSite site previous arms := by
  induction arms generalizing previous with
  | nil => simp [orderedTrunkSteps,lastArmSite]
  | cons a as ih =>
    have ha := hprev a (by simp)
    have he : previous+(site a-previous)=site a := by omega
    simp only [orderedTrunkSteps,List.map_cons,List.sum_cons,lastArmSite]
    rw [← Nat.add_assoc,he]
    exact ih _ _ _ _

theorem lastArmSite_lt (site : A → ℕ) {previous total : ℕ} (arms : List A)
    (hp : previous < total) (ha : ∀ a ∈ arms, site a < total) :
    lastArmSite site previous arms < total := by
  induction arms generalizing previous with
  | nil => exact hp
  | cons a as ih =>
    exact ih (ha a (by simp)) (fun b hb => ha b (List.mem_cons_of_mem a hb))

/-- Actual physical lengths, together with their exact numerical coverage.
There are no graph providers or additional vertices in this data. -/
structure OrderedTrunkLengths (total : ℕ) (site side : A → ℕ) where
  left : ℕ
  firstSide : ℕ
  right : ℕ
  steps : List TrunkArmStep
  leftPositive : 0 < left
  rightPositive : 0 < right
  total_eq : total=left+(steps.map TrunkArmStep.trunkLength).sum+right
  specs : ∀ p : ℕ × ℕ, p ∈ (left,firstSide)::trunkSpecs left steps ↔
    ∃ a, site a=p.1 ∧ side a=p.2

/-- Read the exact branch lengths off any complete, strictly ordered list of
actual arms. Empty-arm sources are paths and are handled separately. -/
def orderedTrunkLengths (total : ℕ) (site side : A → ℕ) (a : A) (arms : List A)
    (hcomplete : ∀ b, b=a ∨ b∈arms)
    (horder : (a::arms).Pairwise (fun b c => site b < site c))
    (hinterior : ∀ b, 0 < site b ∧ site b < total)
    (hside : ∀ b, 0 < side b) : OrderedTrunkLengths total site side where
  left := site a
  firstSide := side a
  right := total-lastArmSite site (site a) arms
  steps := orderedTrunkSteps site side (site a) arms
    (List.pairwise_cons.mp horder).1 (List.pairwise_cons.mp horder).2 (fun b _ => hside b)
  leftPositive := (hinterior a).1
  rightPositive := by
    have := lastArmSite_lt site arms (hinterior a).2 (fun b _ => (hinterior b).2)
    omega
  total_eq := by
    rw [orderedTrunkSteps_total]
    have := lastArmSite_lt site arms (hinterior a).2 (fun b _ => (hinterior b).2)
    omega
  specs := by
    intro p
    rw [orderedTrunkSteps_specs,List.mem_cons,List.mem_map]
    constructor
    · rintro (h | ⟨b,hb,h⟩)
      · exact ⟨a,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
      · exact ⟨b,congrArg Prod.fst h,congrArg Prod.snd h⟩
    · rintro ⟨b,hb,hc⟩
      rcases hcomplete b with rfl | hmem
      · exact Or.inl (Prod.ext hb.symm hc.symm)
      · exact Or.inr ⟨b,hmem,Prod.ext hb hc⟩

/-- The literal target graph is isomorphic to the actual flat source, using
only the computed physical lengths. -/
noncomputable def OrderedTrunkLengths.iso {total : ℕ} {site side : A → ℕ}
    (D : OrderedTrunkLengths total site side) (hinj : Function.Injective site) :
    flatSpineGraph total A site side ≃g
      (attachExterior (prescribedTrunk
        (plantJunction (initialExterior D.left D.leftPositive) D.firstSide) D.steps)
          D.right D.rightPositive).graph :=
  flatSpinePrescribedIso total site side hinj D.left D.firstSide D.right D.steps
    D.leftPositive D.rightPositive D.total_eq D.specs

end ExactPath.ValleyPattern
