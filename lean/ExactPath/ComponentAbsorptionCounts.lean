import ExactPath.ComponentAbsorptionIso
import ExactPath.ComponentAbsorptionSites

/-! # Absorbing an actual fixed coordinate block into a new host -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} (G : SimpleGraph V) (O : Orientation G)

/-- A coordinate equality only changes the dependent names of interior
vertices. It never changes an original vertex. -/
def countIso (k l : G.edgeSet → ℕ) (h : k=l) : graph G O k ≃g graph G O l := by
  subst l
  exact SimpleGraph.Iso.refl

@[simp] theorem countIso_original (k l : G.edgeSet → ℕ) (h : k=l) (v : V) :
    countIso G O k l h (.inl v)=.inl v := by subst l; rfl

variable (B : Set G.edgeSet) (a m : G.edgeSet → ℕ)

noncomputable def fixedCount (e : G.edgeSet) : ℕ := by
  classical
  exact if e ∈ B then a e else 0

noncomputable def residualCount (e : G.edgeSet) : ℕ := by
  classical
  exact if e ∈ B then 0 else m e

 theorem fixed_residual_disjoint (e : G.edgeSet) :
    fixedCount G B a e=0 ∨ residualCount G B m e=0 := by
  classical
  by_cases he : e ∈ B <;> simp [fixedCount,residualCount,he]

 theorem fixed_add_residual (hm : ∀ e ∈ B,m e=a e) :
    (fun e => fixedCount G B a e+residualCount G B m e)=m := by
  classical
  funext e
  by_cases he : e ∈ B
  · simp [fixedCount,residualCount,he,hm e he]
  · simp [fixedCount,residualCount,he]

 theorem fixedCount_zero_remaining (S : Set G.edgeSet) :
    ∀ e ∈ S \ B,fixedCount G B a e=0 := by
  classical
  intro e he
  simp [fixedCount,he.2]

 theorem residualCount_zero_off_remaining (S : Set G.edgeSet)
    (hm : ∀ e,e ∉ S → m e=0) : ∀ e,e ∉ S \ B → residualCount G B m e=0 := by
  classical
  intro e he
  by_cases hb : e ∈ B
  · simp [residualCount,hb]
  · have hs : e ∉ S := fun hs => he ⟨hs,hb⟩
    simp [residualCount,hb,hm e hs]

variable [Finite V] (hG : G.IsTree)

/-- The exact new fixed host for the bounded-coordinate branch of induction. -/
noncomputable abbrev absorbedHost := Host G O (fixedCount G B a)

include hG in
 theorem absorbedHost_isTree : (absorbedHost G O B a).IsTree :=
  ComponentSubdivision.isTree G O _ hG

/-- An actual graph isomorphism, derived from all segment endpoints, absorbs
the fixed coordinates and retains every original vertex literally. -/
noncomputable def absorbIso (hm : ∀ e ∈ B,m e=a e) :
    graph (absorbedHost G O B a) (canonicalOrientation _)
      (freshCount G O (fixedCount G B a) (residualCount G B m) hG) ≃g graph G O m :=
  (canonicalDisjointIso G O (fixedCount G B a) (residualCount G B m) hG
    (fixed_residual_disjoint G B a m)).trans
      (countIso G O _ m (fixed_add_residual G B a m hm))

@[simp] theorem absorbIso_original (hm : ∀ e ∈ B,m e=a e) (v : V) :
    absorbIso G O B a m hG hm (.inl (.inl v))=.inl v := by
  simp [absorbIso]

end ExactPath.ComponentAbsorption
