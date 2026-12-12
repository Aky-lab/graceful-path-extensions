import ExactPath.ValleyTrunkIntervals

namespace ExactPath.ValleyPattern
universe u

theorem lastArmSite_eq_getLast {A : Type u} (site : A → ℕ) (first : A) (arms : List A) :
    lastArmSite site (site first) arms=site ((first::arms).getLast (by simp)) := by
  induction arms generalizing first with
  | nil => rfl
  | cons a as ih => simpa only [lastArmSite,List.getLast_cons_cons] using ih a

attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

include hlen hl hr hdeg in
theorem orderedSourceArms_ne_nil (hne : Nonempty P.Off) :
    orderedSourceArms G P hT hlen hl hr hdeg ≠ [] := by
  intro h
  let a := Classical.choice hne
  have ha := mem_orderedSourceArms G P hT hlen hl hr hdeg a
  rw [h] at ha
  exact List.not_mem_nil ha

/-- The left exterior is exactly the prefix up to the first actual arm, and
the right exterior is exactly the suffix after the last actual arm. -/
theorem sourceTrunkLengths_exteriorIntervals (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off) :
    let D := sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne
    let arms := orderedSourceArms G P hT hlen hl hr hdeg
    let hn := orderedSourceArms_ne_nil G P hT hlen hl hr hdeg hne
    D.left=intervalLength length 0 (P.attachmentIndex G hT (arms.head hn)).val ∧
    D.right=intervalLength length (P.attachmentIndex G hT (arms.getLast hn)).val P.walk.length := by
  unfold sourceTrunkLengths
  dsimp only [orderedTrunkLengths]
  constructor
  · rfl
  · rw [lastArmSite_eq_getLast]
    simp only [List.cons_head_tail]
    exact (intervalLength_prefix_sub length
      (show (P.attachmentIndex G hT _).val ≤ P.walk.length by
        exact Nat.le_of_lt_succ (P.attachmentIndex G hT
          ((orderedSourceArms G P hT hlen hl hr hdeg).getLast
            (orderedSourceArms_ne_nil G P hT hlen hl hr hdeg hne))).isLt)).symm

end ExactPath.ValleyPattern
