import ExactPath.ValleyTrunkAssembly

namespace ExactPath.ValleyPattern
universe u

/-- Matching exact occupied sites and physical side lengths gives a bijection
of actual arm fibers. No vertex or graph correspondence is an input. -/
noncomputable def TrunkFlatData.armEquivOfSpecs (D : TrunkFlatData)
    {A : Type u} (site side : A → ℕ) (hinj : Function.Injective site)
    (hspec : ∀ p : ℕ × ℕ, p ∈ D.specs ↔ ∃ a, site a=p.1 ∧ side a=p.2) : A ≃ D.A := by
  classical
  have hex : ∀ a, ∃ b, D.site b=site a ∧ D.side b=side a := by
    intro a
    exact (D.specs_iff (site a,side a)).mp ((hspec _).mpr ⟨a,rfl,rfl⟩)
  let f : A → D.A := fun a => (hex a).choose
  have hf : ∀ a, D.site (f a)=site a ∧ D.side (f a)=side a := fun a => (hex a).choose_spec
  exact Equiv.ofBijective f ⟨by
    intro a b h
    apply hinj
    rw [← (hf a).1,← (hf b).1,h],by
    intro b
    obtain ⟨a,ha,hb⟩ := (hspec (D.site b,D.side b)).mp
      ((D.specs_iff _).mpr ⟨b,rfl,rfl⟩)
    exact ⟨a,D.distinct ((hf a).1.trans ha)⟩⟩

theorem TrunkFlatData.armEquivOfSpecs_site (D : TrunkFlatData)
    {A : Type u} (site side : A → ℕ) (hinj : Function.Injective site)
    (hspec : ∀ p : ℕ × ℕ, p ∈ D.specs ↔ ∃ a, site a=p.1 ∧ side a=p.2) (a : A) :
    D.site (D.armEquivOfSpecs site side hinj hspec a)=site a := by
  exact (Exists.choose_spec ((D.specs_iff (site a,side a)).mp
    ((hspec _).mpr ⟨a,rfl,rfl⟩))).1

theorem TrunkFlatData.armEquivOfSpecs_side (D : TrunkFlatData)
    {A : Type u} (site side : A → ℕ) (hinj : Function.Injective site)
    (hspec : ∀ p : ℕ × ℕ, p ∈ D.specs ↔ ∃ a, site a=p.1 ∧ side a=p.2) (a : A) :
    D.side (D.armEquivOfSpecs site side hinj hspec a)=side a := by
  exact (Exists.choose_spec ((D.specs_iff (site a,side a)).mp
    ((hspec _).mpr ⟨a,rfl,rfl⟩))).2

/-- Exact identification with the target prescribed trunk from only physical
lengths and their occupied junction coordinates. -/
noncomputable def flatSpinePrescribedIso {A : Type u} (total : ℕ)
    (site side : A → ℕ) (hinj : Function.Injective site)
    (left firstSide right : ℕ) (ss : List TrunkArmStep)
    (hl : 0 < left) (hr : 0 < right)
    (htotal : total=left+(ss.map TrunkArmStep.trunkLength).sum+right)
    (hspec : ∀ p : ℕ × ℕ, p ∈ (left,firstSide)::trunkSpecs left ss ↔
      ∃ a, site a=p.1 ∧ side a=p.2) :
    flatSpineGraph total A site side ≃g
      (attachExterior (prescribedTrunk
        (plantJunction (initialExterior left hl) firstSide) ss) right hr).graph := by
  let D := TrunkFlatData.full left firstSide ss right
  have hspec' : ∀ p : ℕ × ℕ, p ∈ D.specs ↔ ∃ a, site a=p.1 ∧ side a=p.2 := by
    intro p
    exact (TrunkFlatData.full_specs left firstSide ss right hl p).trans (hspec p)
  let e := D.armEquivOfSpecs site side hinj hspec'
  have ht : total=D.total := htotal.trans (TrunkFlatData.full_total left firstSide ss right hl).symm
  exact (flatSpineTotal ht site side).trans
    ((flatSpineReindex D.total site side D.site D.side e
      (fun a => (D.armEquivOfSpecs_site site side hinj hspec' a).symm)
      (fun a => (D.armEquivOfSpecs_side site side hinj hspec' a).symm)).trans
      (TrunkFlatData.fullIso left firstSide ss right hl hr).iso.symm)

end ExactPath.ValleyPattern
