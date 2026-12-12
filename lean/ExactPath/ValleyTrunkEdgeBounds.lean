import ExactPath.ValleyTrunkExteriorIntervals

namespace ExactPath.ValleyPattern
universe u

/-- Each actual edge contributes its full physical length to any interval
containing it. -/
theorem intervalLength_edge_le {n : ℕ} (length : Fin n → ℕ)
    (a b : ℕ) (e : Fin n) (ha : a ≤ e.val) (hb : e.val < b) :
    length e ≤ intervalLength length a b := by
  have h := Finset.single_le_sum (f := fun e : Fin n =>
      if a≤e.val ∧ e.val<b then length e else 0)
    (fun i (_ : i∈Finset.univ) => Nat.zero_le _) (Finset.mem_univ e)
  have he : a ≤ e.val ∧ e.val < b := ⟨ha,hb⟩
  simpa only [intervalLength,if_pos he] using h

attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

/-- Original spine edge immediately before this junction. -/
noncomputable def armLeftEdge (a : P.Off) : Fin P.walk.length :=
  ⟨(P.attachmentIndex G hT a).val-1,by
    have := attachmentIndex_interior G P hT hlen hl hr a
    omega⟩

/-- Original spine edge immediately after this junction. -/
noncomputable def armRightEdge (a : P.Off) : Fin P.walk.length :=
  ⟨(P.attachmentIndex G hT a).val,(attachmentIndex_interior G P hT hlen hl hr a).2⟩

/-- Bounded additive physical guards on the two original incident spine
edges suffice for every aggregated target connector and exterior. -/
theorem sourceTrunkLengths_edge_guards (length : Fin P.walk.length → ℕ)
    (hp : ∀ e, 0 < length e) (side : P.Off → ℕ) (hs : ∀ a, 0 < side a)
    (hne : Nonempty P.Off) (C : ℕ)
    (hg : ∀ a, side a ≤ length (armLeftEdge G P hT hlen hl hr a)+C ∧
      side a ≤ length (armRightEdge G P hT hlen hl hr a)+C) :
    let D := sourceTrunkLengths G P hT hlen hl hr hdeg length hp side hs hne
    let arms := orderedSourceArms G P hT hlen hl hr hdeg
    let hn := orderedSourceArms_ne_nil G P hT hlen hl hr hdeg hne
    D.firstSide ≤ D.left+C ∧ side (arms.getLast hn) ≤ D.right+C ∧
      ∀ s∈D.steps, s.sideLength ≤ s.trunkLength+C := by
  let arms := orderedSourceArms G P hT hlen hl hr hdeg
  let hn := orderedSourceArms_ne_nil G P hT hlen hl hr hdeg hne
  let first := arms.head hn
  let last := arms.getLast hn
  have hext := sourceTrunkLengths_exteriorIntervals G P hT hlen hl hr hdeg length hp side hs hne
  have hf := attachmentIndex_interior G P hT hlen hl hr first
  have hb := attachmentIndex_interior G P hT hlen hl hr last
  have hfirst := intervalLength_edge_le length 0 (P.attachmentIndex G hT first).val
    (armLeftEdge G P hT hlen hl hr first) (Nat.zero_le _) (by dsimp [armLeftEdge]; omega)
  have hlast := intervalLength_edge_le length (P.attachmentIndex G hT last).val P.walk.length
    (armRightEdge G P hT hlen hl hr last) le_rfl hb.2
  refine ⟨?_,?_,?_⟩
  · rw [hext.1]
    have hh := (hg first).1
    exact hh.trans (Nat.add_le_add_right hfirst C)
  · rw [hext.2]
    have hh := (hg last).2
    exact hh.trans (Nat.add_le_add_right hlast C)
  · intro s hmem
    obtain ⟨a,b,_,hab,hslen,hside⟩ :=
      sourceTrunkLengths_links G P hT hlen hl hr hdeg length hp side hs hne s hmem
    have hi := attachmentIndex_interior G P hT hlen hl hr b
    have he := intervalLength_edge_le length (P.attachmentIndex G hT a).val
      (P.attachmentIndex G hT b).val (armLeftEdge G P hT hlen hl hr b)
      (by dsimp [armLeftEdge]; change (P.attachmentIndex G hT a).val < (P.attachmentIndex G hT b).val at hab; omega)
      (by dsimp [armLeftEdge]; omega)
    have hg' := (hg b).1
    rw [hside,hslen]
    omega

end ExactPath.ValleyPattern
